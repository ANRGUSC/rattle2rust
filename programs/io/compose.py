"""Instantiate the arbitrary scheduling theorem on all paired certificates."""

from pathlib import Path
import hashlib, json, subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "build/io"


def run():
    terms = []
    for name, num in [("io", 10), ("pulses", 3), ("events", 4)]:
        items = json.loads((HERE.parent / name / "results.json").read_bytes())
        if len(items) != num:
            raise ValueError("missing records")
        for row in items:
            d = ROOT / "build" / name / row["name"]
            if (
                hashlib.sha256((d / "binary.json").read_bytes()).hexdigest()
                != row["lifted"]
            ):
                raise ValueError("changed input")
            terms.append(
                f'  (get (include_str "../{name}/{row["name"]}/binary.json"),{row["states"]})'
            )
    code = (
        """import Schedule
open IOProof IOProof.Schedule
namespace Campaign
def get (s : String) := (IOProof.read s).getD default
def cases : Array (Binary × Nat) := #[\n"""
        + ",\n".join(terms)
        + """
]
abbrev Index := Fin """
        + str(len(terms))
        + """
def app (i : Index) := cases[i.val]!.1
def count (i : Index) := cases[i.val]!.2
theorem complete : ∀ i : Index, verify (app i) (count i) = true := by native_decide

-- The selected applications may repeat, and the shared environment may
-- update arbitrary state between any two requests, across all instances.
theorem everySchedule {ι δ : Type} [DecidableEq ι] (select : ι → Index)
    (policy : Policy ι δ) (n : Nat) (d : δ) :
    ∃ report,
      play policy (fun i => observe (app (select i)) false) n d
        (fun i => (start (app (select i))).1) = some report ∧
      play policy (fun i => observe (app (select i)) true) n d
        (fun i => (start (app (select i))).2) = some report :=
  machines policy (app ∘ select) (count ∘ select) (fun i => complete (select i)) n d
#print axioms everySchedule
end Campaign
"""
    )
    witness = OUT / "Campaign.lean"
    witness.write_text(code)
    subprocess.run(["lean", "-s", "262144", witness], check=True)


if __name__ == "__main__":
    run()
