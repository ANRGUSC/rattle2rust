"""Emit the unoptimized command trees used in the five C3 proofs."""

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

    print("import Exec\nnamespace Embedded")
    for stem, folder, name in [
        ("button", "held", "FunctionalInterruptStruct"),
        ("counter", "ports", "StartCounter"),
        ("single", "held", "LEDCSingleChannel"),
        ("software", "held", "LEDCSoftwareFade"),
        ("delta", "held", "SigmaDelta"),
    ]:
        data = (ROOT / f"espbench/{folder}/{name}.rt").read_bytes()
        p = lift(data)
        assert p["slots"] == (3 if stem in ("button", "counter") else 2)
        print("-- " + name + " SHA256 " + hashlib.sha256(data).hexdigest())
        print(
            "def "
            + stem
            + " : Cmd :=\n  "
            + term(p["body"]).replace(" (.seq ", "\n  (.seq ").lstrip()
        )
    print("end Embedded")
