from fields import OUT, items, HERE, fields, source
from frontends.rattle import compiler, projections
from r2r.contract_study import write_json
from r2r.grammar import grammar


def mutate(work, table):
    import subprocess
    from r2r.front import demand

    old = "(word / 1) % 256"
    demand(old in table, "missing control")
    (work / "headers.tsv").write_text(table.replace(old, "(word / 1) % 255", 1))
    r = subprocess.run(
        [work / "driver", "cache"],
        cwd=work,
        text=True,
        capture_output=True,
        timeout=600,
    )
    demand(
        r.returncode == 1 and "in `Results`" in r.stderr and "255" in r.stderr,
        r.stderr[:500],
    )
    return [
        dict(before=old, after="(word / 1) % 255", diagnostic=r.stderr.splitlines()[0])
    ]


if __name__ == "__main__":
    pairs = [(b, None) for _, b, *rest in items()]
    (OUT / "headers.tsv").write_text(compiler.rows(pairs))
    (OUT / "Elaborated.antt").write_text(projections.elaborate(pairs))
    write_json(
        OUT / "elaboration.json", compiler.replay(OUT, pairs, controls_for=mutate)
    )
    for i in range(0, 100, 10):
        print(
            i,
            grammar(
                "\n".join(source(*r) for r in list(fields())[i : i + 10]),
                OUT / "grammar",
            ),
            flush=True,
        )
