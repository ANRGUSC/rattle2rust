"""Materialize a Lean proof binding exact generated text to all 100 C++ images."""

from run import OUT, INPUT, HERE, sha, inputs
import json
import subprocess

PROOF = r"""import Dispatch
open Lean AOT OpenApp
def apps := parse (include_str "apps.json")
def texts : Array String := ((Json.parse (include_str "sources.json") >>= fromJson?).toOption).getD #[]
theorem boundSources : checkSet apps texts = true := by native_decide
theorem certified (i : Fin 100) :
    ∃ a, apps[i.val]? = some a ∧ verified a texts[i.val]! = true :=
  each apps texts boundSources i

-- Force every PC to select the first operation. Violation must be detected for
-- each individual executable, whether or not the changed PC was ever reached.
def reject (a : App) : Bool :=
  let c := generate a.code
  let first := (lookup c 65536).getD default
  !check a.code { c with root := .leaf 0, parts := #[.leaf first] }

theorem badRouting : apps.all reject = true := by native_decide
#print axioms certified
#print axioms badRouting
"""


def verify():
    sources = []
    apps = []
    for split in ("dev", "held"):
        for record in json.loads((OUT / (split + ".json")).read_bytes()):
            i = len(apps) + 1
            if i != record["index"]:
                raise ValueError("order")
            inputs(i)
            src = (OUT / f"{i:03}" / "Program.rt").read_bytes()
            if sha(src) != record["source_sha256"]:
                raise ValueError(("program drift", i))
            sources.append(src.decode())
            apps.append(json.loads((INPUT / f"{i:03}" / "app.json").read_bytes()))
    (OUT / "apps.json").write_text(json.dumps(apps, separators=(",", ":")))
    (OUT / "sources.json").write_text(json.dumps(sources))
    (OUT / "All.lean").write_text(PROOF)
    subprocess.run(["lean", "-s", "65536", OUT / "All.lean"], check=True)


if __name__ == "__main__":
    verify()
