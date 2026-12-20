"""Certify arbitrary sequences of fresh-volume boots and the common loop response."""

from prepare import DEV, HELD, OUT, ROWS, Path, hashlib, json, subprocess
from study import cases
import resource
import struct


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def certify(i):
    (case,) = cases([i])
    d = OUT / case["name"]
    trace = case.pop("trace")
    case.pop("expected")
    events = []
    for row in trace:
        if row[0] == 0:
            events.append(dict(code=row[1], arg=row[2], calls=[], target=0))
        else:
            events[-1]["calls"].append(row)
    cold = events[0::3]
    if len(cold) != 7 or any(e["code"] != 0 for e in cold):
        raise ValueError("boot")
    polls = events[1::3] + events[2::3]
    if len(polls) != 14 or any(e != polls[0] or e["code"] != 1 for e in polls):
        raise ValueError("poll")
    edges = cold + [polls[0]]
    table = dict(
        port=dict(**case, trace=[]), width=len(edges), states=[[0] * 128], rows=[edges]
    )
    raw = json.dumps(table, separators=(",", ":")).encode()
    (d / "table.json").write_bytes(raw)
    # A wrong argument on the first observable operation must invalidate the whole table.
    edges[0]["calls"][0][1] ^= 1
    (d / "bad.json").write_text(json.dumps(table, separators=(",", ":")))
    edges[0]["calls"][0][1] ^= 1
    (d / "Check.lean").write_text("""import Complete
open FiniteApp
def src := include_str "table.json"
theorem valid : checked src = true := by native_decide
def anyHistory := correspondence src valid
theorem mutant : checked (include_str "bad.json") = false := by native_decide
#print axioms anyHistory
""")
    subprocess.run(["lean", "-s", "524288", d / "Check.lean"], check=True)
    calls = b"".join(struct.pack("<4I", *x) for x in trace)
    if calls != (d / "events.bin").read_bytes():
        raise ValueError("witness drift")
    return dict(
        index=i,
        name=case["name"],
        blob=ROWS[i - 1]["blob"],
        events=len(events),
        calls=len(trace) - len(events),
        port=digest((d / "program.rt").read_bytes()),
        table=digest(raw),
        trace=digest(calls),
        inputs=len(edges),
        mutation_rejected=True,
    )


if __name__ == "__main__":
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != -1 and soft < 536870912:
        resource.setrlimit(resource.RLIMIT_STACK, (536870912, hard))
    rows = [certify(i) for i in DEV + HELD]
    (OUT / "certificates.json").write_text(json.dumps(rows, indent=2) + "\n")
