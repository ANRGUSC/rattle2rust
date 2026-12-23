"""Campaign 6 evaluation design, not a verifier or a coverage result."""
import argparse
import collections
import csv
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from r2r.front import E, parse

BASE = "b0ce58ab1b5b4e2052d4dbe0e8a188b8e6a84b5c"
SALT = "rattle2rust-campaign6-v1"
MANIFEST = ROOT / "contracts/campaign6-evaluation/roster.json"
OPS = {"wrapping_add", "wrapping_sub", "wrapping_mul", "^", "&", "|"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def shape(expr):
    yield expr.op
    for child in expr.args:
        if isinstance(child, E):
            yield from shape(child)


def chain(expr, first, second):
    """AST shape only: not acceptance by the Campaign 5 validator."""
    if expr.op == "var":
        return expr.args == (first,)
    if expr.op not in OPS or len(expr.args) != 2:
        return False
    left, right = expr.args
    return (isinstance(left, E) and isinstance(right, E)
            and right.op == "var" and right.args == (second,)
            and chain(left, first, second))


def build(root):
    table = root / "diverse/benchmark.tsv"
    rows = list(csv.DictReader(table.read_text().splitlines(), delimiter="\t"))
    groups = collections.defaultdict(list)
    for row in rows:
        groups[row["category"]].append(row)
    assert len(rows) == 100 and len({r["id"] for r in rows}) == 100
    caps = {g: len(rs) * 20 // len(rows) for g, rs in groups.items()}
    remainder = 20 - sum(caps.values())
    order = sorted(groups, key=lambda g: (-(len(groups[g]) * 20 % len(rows)), g))
    for g in order[:remainder]:
        caps[g] += 1

    programs = []
    sources = {}
    for group, members in sorted(groups.items()):
        relative = f"diverse/src/{group}.rt"
        data = (root / relative).read_bytes()
        sources[relative] = digest(data)
        functions = {f.name: f for f in parse(data.decode())}
        expected = {f'app_{r["id"]}' for r in members}
        assert {name for name in functions if name.startswith("app_")} == expected
        rank = sorted(members, key=lambda r: (digest(f'{SALT}:{group}:{r["id"]}'.encode()), r["id"]))
        held_out = {r["id"] for r in rank[:caps[group]]}
        for row in sorted(members, key=lambda r: r["id"]):
            symbol = "app_" + row["id"]
            fn = functions[symbol]
            ops = dict(sorted(collections.Counter(shape(fn.body)).items()))
            eligible = (list(fn.args.values()) == ["u32", "u32"] and fn.ret == "u32"
                        and fn.body.op != "var" and chain(fn.body, *fn.args))
            programs.append({
                "id": row["id"], "category": group, "source": relative,
                "symbol": symbol, "scope": row["scope"],
                "split": "held-out" if row["id"] in held_out else "development",
                "ast_ops": ops, "campaign5_chain_shape": eligible,
            })
    assert collections.Counter(p["split"] for p in programs) == {"development": 80, "held-out": 20}
    return {
        "schema": 1, "source_base": BASE, "split_salt": SALT,
        "benchmark_sha256": digest(table.read_bytes()),
        "source_sha256": sources, "programs": programs,
    }


def validate(root, manifest):
    actual = build(root)
    if manifest != actual:
        raise ValueError("Frozen roster differs from checked-out sources or deterministic split")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    action = cli.add_mutually_exclusive_group(required=True)
    action.add_argument("--freeze", action="store_true")
    action.add_argument("--check", action="store_true")
    args = cli.parse_args()
    if args.freeze:
        MANIFEST.write_text(json.dumps(build(ROOT), indent=2, sort_keys=True) + "\n")
    frozen = json.loads(MANIFEST.read_text())
    validate(ROOT, frozen)
    for split in ("development", "held-out"):
        programs = [p for p in frozen["programs"] if p["split"] == split]
        print(f"{split}: {len(programs)}; chain-shape={sum(p['campaign5_chain_shape'] for p in programs)}; "
              f"categories={dict(sorted(collections.Counter(p['category'] for p in programs).items()))}")


if __name__ == "__main__":
    main()
