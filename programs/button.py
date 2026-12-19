"""Emit the unoptimized command tree consumed by the C3 correspondence theorem."""

import json, hashlib
from lift import ROOT, lift


def term(t):
    if isinstance(t, int):
        return str(t)
    if isinstance(t, str):
        return "." + t
    ((kind, x),) = t.items()
    fields = [
        json.dumps(v) if kind == "bin" and k == "op" else term(v) for k, v in x.items()
    ]
    return "(." + kind + " " + " ".join(fields) + ")"


if __name__ == "__main__":
    data = (ROOT / "espbench/held/FunctionalInterruptStruct.rt").read_bytes()
    p = lift(data)
    assert p["slots"] == 3
    print(
        "import Exec\nnamespace Embedded\n-- SHA256 " + hashlib.sha256(data).hexdigest()
    )
    print(
        "def button : Cmd :=\n  "
        + term(p["body"]).replace(" (.seq ", "\n  (.seq ").lstrip()
    )
    print("end Embedded")
