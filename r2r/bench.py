from .build import *
from .front import parse
from .corpus import programs, upstream, challenge
from .proof import prepare, verify, ROOT
import resource

TARGETS = ("rv32im", "rv32imc")
clock = time.perf_counter


def benchmark(folder, split="dev", limit=0, proofs=0, qemu_count=0):
    folder.mkdir(exist_ok=True, parents=True)
    t0 = clock()
    rows = []
    jobs = []
    seen = set()
    sources = (
        list(programs())
        if split == "dev"
        else list(challenge()) if split == "challenge" else list(upstream(split))
    )
    for group, s in sources[: limit or None]:
        row = {
            "family": group,
            "source": s,
            "parsed": False,
            "translated": False,
            "calls": 0,
            "tokens": 0,
            "usd": 0,
            "repairs": 0,
        }
        rows.append(row)
        t = clock()
        try:
            (f,) = parse(s)
            row["parsed"] = True
            row["name"] = f.name
            rust([f])
            row["translated"] = True
            if f.name in seen:
                f.name = "fragment" + str(len(rows))
            seen.add(f.name)
            jobs.append((f, row))
        except (ValueError, KeyError, IndexError) as e:
            row["failure"] = str(e)[:300]
        row["translate_ms"] = round((clock() - t) * 1000, 4)
    result = {
        "split": split,
        "commit": command(["git", "rev-parse", "HEAD"], ROOT).strip(),
        "rustc": command(["rustc", "-V"]).strip(),
        "rows": rows,
        "batch_s": {},
    }

    def save():
        result["wall_s"] = clock() - t0
        result["peak_child_kib"] = resource.getrusage(
            resource.RUSAGE_CHILDREN
        ).ru_maxrss
        result["peak_self_kib"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        (folder / "results.json").write_text(
            json.dumps(result, indent=1, ensure_ascii=False) + "\n"
        )

    save()
    if not jobs:
        return result
    # Compile a batch and garbage collect all other functions at link time.
    src = folder / "bench.rs"
    cases = {}
    todo = []
    for chunk in range(0, len(jobs), 128):
        items = jobs[chunk : chunk + 128]
        src.write_text(rust([f for f, _ in items]))
        for target in ("host", *TARGETS):
            t = clock()
            obj = folder / (target + ".o")
            try:
                compile_rs(src, obj, target)
            except ValueError as e:
                for _, row in items:
                    row[target] = {"error": str(e)[:300]}
                continue
            result["batch_s"][f"{chunk}_{target}"] = clock() - t
            for k, (f, row) in enumerate(items, chunk):
                rec = row[target] = {"compiled": True}
                if target == "host":
                    continue
                try:
                    t = clock()
                    elf = folder / (f.name + "_" + target + ".elf")
                    link(obj, elf, "r2r_" + f.name, target)
                    addr, raw = code(elf)
                    rec.update(
                        linked=True,
                        text_bytes=len(raw),
                        elf_bytes=elf.stat().st_size,
                        text_sha256=hashlib.sha256(raw).hexdigest(),
                        elf_sha256=hashlib.sha256(elf.read_bytes()).hexdigest(),
                        link_ms=(clock() - t) * 1000,
                    )
                    if k not in cases:
                        cases[k] = vectors(f)
                    t = clock()
                    rec["passed"] = emulate(elf, cases[k])
                    rec["emulate_ms"] = (clock() - t) * 1000
                    if k < qemu_count:
                        rec["qemu"] = qemu(elf, cases[k], target)
                    if k < proofs:
                        todo.append((f, elf, rec))
                except Exception as e:
                    rec["error"] = str(e)[:300]
        print("completed", chunk + len(items), len(jobs), flush=True)
        save()
    if todo:
        lift = prepare()
        for f, elf, rec in todo:
            t = clock()
            try:
                rec["proof"] = verify(f, elf, lift)
            except Exception as e:
                rec["proof_error"] = str(e)[-400:]
            rec["proof_s"] = clock() - t
            print(elf.name, rec.get("proof", rec.get("proof_error")), flush=True)
            save()
    return result
