"""Generate a source port and independently generate the native RV32 reference."""

from frontend import OUT, manifest, select, sha
from lower import Lower
import ir, sys, json, traceback


def translate(i):
    d = OUT / f"{i:03}"
    raw = (d / "source.ll").read_bytes()
    row = manifest()[i - 1]
    index = OUT / (row["split"] + "-ir.json")
    if index.exists():
        expected = next(v for v in json.loads(index.read_bytes()) if v["index"] == i)
        if expected["ir"] != sha(raw) or expected["blob"] != row["blob"]:
            raise ValueError("IR/source identity mismatch")
    src, syms, aliases = ir.prepare(raw)
    ctx, m = ir.parse(src)
    try:
        ir.compile_native(m, d / "reference.o")
    finally:
        ir.close(ctx, m)
    ctx, m = ir.parse(src)
    try:
        ir.scalarize(m)
        parts, info = Lower(m, syms, aliases).emit()
        (d / "Program.rt").write_text("".join(parts))
        (d / "model.json").write_text(json.dumps(info, indent=2) + "\n")
    finally:
        ir.close(ctx, m)
    return info


if __name__ == "__main__":
    manifest()
    failures = []
    for i in select(sys.argv[1]):
        try:
            print(i, translate(i)["stats"], flush=True)
        except Exception as e:
            print(i, "FAILED", repr(e), flush=True)
            traceback.print_exc()
            failures.append(i)
    if failures:
        sys.exit(1)
