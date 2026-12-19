"""Batch decoding and kernel checking. Split a failed batch and count only clean runs."""

from r2r.proof import *
from r2r.front import parse
from r2r.build import command
import json, resource, time, argparse


def batch(folder, limit, offset=0, state_only=False):
    lift = prepare()
    data = json.loads((folder / "results.json").read_text())
    out = folder / ("state" if state_only else "certificates")
    out.mkdir(exist_ok=True)
    t = time.monotonic()
    todo = []
    words = {}
    results = []
    original = lift.decode_words
    for r in data["rows"][offset : offset + limit]:
        if not r.get("translated"):
            continue
        (f,) = parse(r["source"])
        for target in ("rv32im", "rv32imc"):
            if not r.get(target, {}).get("passed"):
                continue
            elf = folder / (f.name + "_" + target + ".elf")
            demand(
                hashlib.sha256(elf.read_bytes()).hexdigest() == r[target]["elf_sha256"],
                "ELF drift",
            )
            a, raw = code(elf)
            i = 0
            while i < len(raw):
                width = 4 if raw[i] & 3 == 3 else 2
                words[str(int.from_bytes(raw[i : i + width], "little"))] = None
                i += width
            todo.append((f, elf))
    # The C decoder dispatches 32-bit words to the ordinary decoder.
    cache = dict(zip(words, original(list(words), "tools/DecodeC.lean"), strict=True))
    lift.decode_words = lambda seq, driver: (cache[x] for x in seq)

    def process(items):
        if not items:
            return
        name = items[0][0]["elf"] + "_" + str(len(items))
        file = out / (name + ".lean")
        imports = set()
        blocks = []
        goals = []
        for row, m, gs in items:
            imports.update(l for l in m.splitlines() if l.startswith("import "))
            blocks.append(
                "\n".join(l for l in m.splitlines() if not l.startswith("import "))
            )
            goals.extend(gs)
        file.write_text("\n".join(sorted(imports)) + "\n" + "\n".join(blocks))
        try:
            check(file, goals)
        except Exception as ex:
            file.unlink(missing_ok=True)
            if len(items) > 1:
                process(items[: len(items) // 2])
                process(items[len(items) // 2 :])
            else:
                items[0][0]["error"] = str(ex)[-400:]
        else:
            for row, m, gs in items:
                row["level"] = "scalar" if len(gs) > 1 else "state"
                row["module"] = file.name

    width = 48 if state_only else 12
    for i in range(0, len(todo), width):
        items = []
        for f, elf in todo[i : i + width]:
            row = {"elf": elf.stem}
            results.append(row)
            try:
                if state_only:
                    name = "Cert_" + elf.stem
                    gs = [name + ".correspondence"]
                    m = (
                        lift.generate(elf.read_bytes(), name, state_only=True)
                        + "\n#print axioms "
                        + gs[0]
                        + "\n"
                    )
                else:
                    m, gs = produce(lift, f, elf, "Cert_" + elf.stem)
                items.append((row, m, gs))
            except Exception as ex:
                row["error"] = str(ex)[:300]
        process(items)
        report = {
            "commit": command(["git", "rev-parse", "HEAD"], ROOT).strip(),
            "offset": offset,
            "limit": limit,
            "elapsed_s": time.monotonic() - t,
            "peak_child_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
            "rows": results,
        }
        (
            folder / (("state-" if state_only else "proof-") + str(offset) + ".json")
        ).write_text(json.dumps(report, indent=1) + "\n")
        print(
            len(results),
            sum("level" in r for r in results),
            round(report["elapsed_s"], 2),
            flush=True,
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("dir", type=Path)
    p.add_argument("limit", type=int)
    p.add_argument("--offset", type=int, default=0)
    p.add_argument("--state-only", action="store_true")
    a = p.parse_args()
    batch(a.dir, a.limit, a.offset, a.state_only)
