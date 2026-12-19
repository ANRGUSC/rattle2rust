"""OpenAI-compatible local/API inference or deterministic replay. No arbitrary code execution."""

import json, os, urllib.request, hashlib, time, subprocess
from dataclasses import replace
from .front import *
from .build import build, emulate, vectors
from .rust import rust
from .semantics import validate
from .proof import verify

SCHEMA = {
    "type": "object",
    "properties": {"expression": {"type": "string", "maxLength": 1500}},
    "additionalProperties": False,
    "required": ["expression"],
}


class Model:
    def __init__(self, replay=None, record=None):
        self.replay = replay
        self.record = record
        self.history = []

    def ask(self, prompt):
        key = hashlib.sha256(prompt.encode()).hexdigest()
        if self.replay is not None:
            demand(key in self.replay, "no replay for " + key)
            rec = self.replay[key]
        else:
            url = os.environ["R2R_ENDPOINT"]
            headers = {"Content-Type": "application/json"}
            if os.getenv("R2R_TOKEN"):
                demand(url.startswith("https://"), "use HTTPS for API keys")
                headers["Authorization"] = "Bearer " + os.environ["R2R_TOKEN"]
            data = {
                "model": os.environ["R2R_MODEL"],
                "temperature": 0,
                "max_tokens": 384,
                "messages": [{"role": "user", "content": prompt}],
                "response_format": {
                    "type": "json_schema",
                    "json_schema": {
                        "name": "rewrite",
                        "strict": True,
                        "schema": SCHEMA,
                    },
                },
            }
            with urllib.request.urlopen(
                urllib.request.Request(url, json.dumps(data).encode(), headers),
                timeout=90,
            ) as response:
                r = json.load(response)
            rec = {
                "response": r["choices"][0]["message"]["content"],
                "usage": r.get("usage"),
                "model": data["model"],
            }
            if self.record is not None:
                self.record[key] = rec
        self.history.append({"prompt_hash": key, **rec})
        obj = json.loads(rec["response"])
        demand(
            type(obj) == dict
            and set(obj) == {"expression"}
            and type(obj["expression"]) == str
            and len(obj["expression"]) <= 1500,
            "invalid response schema",
        )
        return obj["expression"]


def request(f, arm, feedback):
    mode = (
        "Translate directly to a Rust expression."
        if arm == "A"
        else "Supply the missing rule as an equivalent scalar expression. Use elementary u32 operations."
    )
    return (
        mode
        + " Reply only with JSON containing expression. Keep argument names. No unsafe, pointers, macros, new functions, comments or side effects. Use explicit wrapping methods for modular arithmetic.\n"
        + f.src
        + "\nFeedback: "
        + feedback
    )


def candidate(f, s):
    demand("//" not in s and len(s) < 1501, "invalid expression")
    p = Parser(s)
    body = p.expr({n: E("var", (n,), t) for n, t in f.args.items()})
    demand(p.peek() is None and f.ret == body.ty, "invalid candidate")
    return replace(f, body=body)


def direct(f, expression):
    # Only reached after full expression parsing. Preserve the proposed Rust text for arm A.
    params = ", ".join(n + ": " + t for n, t in f.args.items())
    clauses = "".join(f"// {k} {label} {{ {text} }}\n" for k, label, text in f.clauses)
    return f'#![no_std]\n{clauses}#[no_mangle]\npub extern "C" fn r2r_{f.name}({params}) -> {f.ret} {{ {expression} }}\n'


def diagnostic(err):
    # Use stable diagnostic categories in prompts. Avoid sending build paths or environment data.
    for line in str(err).splitlines():
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if isinstance(j, dict) and j.get("level") == "error":
            return str((j.get("code") or {}).get("code")) + " " + j["message"]
    return str(err).splitlines()[0][:240]


def attempt(f, arm, model, folder, target="rv32im", budget=3):
    validate(f)
    try:
        base = rust([f], allow_proposal=False)
    except ValueError as e:
        if "requires rule:" not in str(e):
            raise
        base = None
    if arm == "B" and base is None:
        raise ValueError("unresolved rule")
    feedback = ""
    for i in range(budget if arm in ("D", "E") else 1):
        try:
            if arm != "A" and base and not i:
                g = f
                program = base
            else:
                proposal = model.ask(request(f, arm, feedback))
                g = candidate(f, proposal)
                validate(g)
                program = (
                    direct(f, proposal)
                    if arm == "A"
                    else rust([g], allow_proposal=True)
                )
            out = folder / str(i)
            elf = build([g], out, target, program)[g.name]
            emulate(elf, vectors(f))
            validate(f, g.body)
            proof = verify(f, elf) if arm == "E" else None
            if arm == "E" and proof != "application":
                raise ValueError("Lean application theorem not closed: " + proof)
            return {"iterations": i, "proof": proof, "rust": program}
        except (ValueError, subprocess.TimeoutExpired) as e:
            feedback = diagnostic(e)
            if feedback.startswith("safety, contract"):
                feedback = "Overflow, contract violation or inequivalence. Avoid unchecked arithmetic."
            if model.history:
                feedback += " Previous response: " + model.history[-1]["response"]
            if arm not in ("D", "E"):
                raise
    raise ValueError(feedback)
