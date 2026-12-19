"""Paired pilot. Local llama.cpp, API or replay. Run only on original example inputs."""

from r2r.model import *
from r2r.proof import ROOT
from pathlib import Path
import argparse, resource


class Local(Model):
    def __init__(self, path, cache):
        self.memo = cache
        super().__init__()
        import llama_cpp

        self.digest = hashlib.sha256(path.read_bytes()).hexdigest()
        self.ll = llama_cpp.Llama(
            model_path=str(path),
            n_ctx=1024,
            n_threads=3,
            n_batch=128,
            seed=123,
            verbose=False,
        )
        self.grammar = llama_cpp.LlamaGrammar.from_string(
            r"""root ::= "{" ws "\"expression\"" ws ":" ws "\"" [a-zA-Z0-9_ ().,+*/%&^|!<>=~{}-]+ "\"" ws "}"
ws ::= [ \t\n]*""",
            verbose=False,
        )

    def ask(self, prompt):
        key = hashlib.sha256(prompt.encode()).hexdigest()
        if key in self.memo:
            self.replay = self.memo
            return super().ask(prompt)
        message = (
            "<|im_start|>system\nYou translate scalar functions to safe Rust. Output one JSON object.<|im_end|>\n<|im_start|>user\n"
            + prompt
            + "<|im_end|>\n<|im_start|>assistant\n"
        )
        r = self.ll(
            message,
            temperature=0,
            max_tokens=96,
            grammar=self.grammar,
            stop=["<|im_end|>"],
        )
        self.replay = {
            key: {
                "response": r["choices"][0]["text"],
                "model": self.digest,
                "usage": r["usage"],
            }
        }
        self.memo.update(self.replay)
        return super().ask(prompt)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--gguf", type=Path)
    p.add_argument("--api", action="store_true")
    p.add_argument("--cache", type=Path)
    p.add_argument("--out", type=Path, default=Path("build/ablation"))
    a = p.parse_args()
    a.out.mkdir(exist_ok=True, parents=True)
    replay = (
        None
        if a.api or a.gguf
        else json.loads((ROOT / "results/replay.json").read_text())
    )
    if replay is not None:
        replay.update(json.loads((ROOT / "results/replay-additions.json").read_text()))
    model = (
        Local(a.gguf, json.loads(a.cache.read_text()) if a.cache else {})
        if a.gguf
        else Model(replay)
    )
    sources = [
        (ROOT / f"examples/{n}.rt").read_text()
        for n in ["bounded", "max", "mac", "packet", "fir", "midpoint"]
    ]
    sources += [
        "pub fn " + n + "(x: u32, y: u32) -> u32 { " + e + " }\n"
        for n, e in [
            ("smooth", "x.midpoint(24)"),
            ("dampen", "x.midpoint(y) >> 1"),
            ("offset", "x.midpoint(y).wrapping_add(1)"),
            ("range", "x.abs_diff(y)"),
        ]
    ]
    data = []
    records = {}
    for arm in "ABCDE":
        for src in sources:
            f = parse(src)[0]
            t = time.monotonic()
            model.history.clear()
            row = {"arm": arm, "name": f.name, "source": src, "accepted": False}
            try:
                out = attempt(f, arm, model, a.out / arm / f.name)
                row.update(out, accepted=True)
            except Exception as e:
                row["failure"] = diagnostic(e)
            history = list(model.history)
            row.update(
                wall_s=time.monotonic() - t,
                calls=len(history),
                retries=max(0, len(history) - 1),
                tokens=sum((x["usage"] or {}).get("total_tokens", 0) for x in history),
                api_usd=None if a.api else 0,
                history=history,
            )
            for rec in history:
                records[rec["prompt_hash"]] = {
                    k: v for k, v in rec.items() if k != "prompt_hash"
                }
            if a.gguf:
                demand(
                    all(rec["model"] == model.digest for rec in history), "model drift"
                )
            data.append(row)
            print(
                arm,
                f.name,
                row["accepted"],
                row["calls"],
                row.get("failure", "")[:70],
                flush=True,
            )
            (a.out / "ablation.json").write_text(
                json.dumps(data, indent=1, ensure_ascii=False) + "\n"
            )
            (a.out / "replay.json").write_text(json.dumps(records, indent=1) + "\n")


if __name__ == "__main__":
    main()
