"""Check that semantic changes to optimized IR are visible to the trace relation."""

from source import OUTPUT, compile_ir, lower
import subprocess


def run():
    doc = ["import TraceIR", "open Embedded Wake"]
    for name, old, new in [
        ("Timer", "i32 noundef 5000000", "i32 noundef 5000001"),
        ("External", "i32 noundef 33, i32 noundef 1", "i32 noundef 33, i32 noundef 0"),
        ("Touch", "i32 noundef 500", "i32 noundef 501"),
    ]:
        app = name + "WakeUp"
        ir, blob = compile_ir(app)
        if ir.count(old) != 1:
            raise ValueError(old)
        # The witnesses use concrete IR executions and require no native compiler axiom.
        doc += [
            lower("Mutant" + app, ir.replace(old, new), blob),
            f"example : llvmMutant{app} 0 2 1 ≠ llvm{app} 0 2 1 := by decide",
            f"example : llvm{app} 2147483647 0 0 = none := by decide",
        ]
        for bad in [
            ir.replace("nsw", "nuw"),
            ir.replace("@sleep_now", "@restart"),
            ir.replace("@operation", "@unknown"),
            ir.replace("icmp ult", "icmp slt"),
        ]:
            try:
                lower(app, bad, blob)
            except ValueError:
                continue
            raise ValueError("accepted unsupported operation")
    path = OUTPUT / "Negative.lean"
    path.write_text("\n".join(doc) + "\n")
    subprocess.run(["lean", path], check=True)


if __name__ == "__main__":
    run()
