"""Lift paired ELF text/data and entry symbols into independently checked Lean runs."""

import hashlib, json, subprocess, sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

from elftools.elf.elffile import ELFFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / "build/io"
sys.path.insert(0, str(HERE.parent / "finite"))
from pairs import FLAGS, IRQ, read_image


def sha(data):
    return hashlib.sha256(data).hexdigest()


def extract(path, name, expected=None):
    symbols, code, _, digest = read_image(path)
    if expected and expected != digest:
        raise ValueError((name, "ELF digest mismatch", expected, digest))
    if sorted(code) != list(range(65536, 65536 + len(code) * 4, 4)):
        raise ValueError("non-contiguous text")
    sdata = []
    with path.open("rb") as f:
        for s in ELFFile(f).iter_sections():
            if not s.data_size or not s["sh_flags"] & 2:
                continue
            if s["sh_flags"] & 4:
                if s.name != ".text" or s["sh_flags"] & 1:
                    raise ValueError(s.name)
                continue
            sdata.append(
                dict(
                    base=s["sh_addr"],
                    bytes=list(s.data()),
                    writable=bool(s["sh_flags"] & 1),
                )
            )
    return dict(
        text=[code[p] for p in sorted(code)],
        sections=sdata,
        setup=symbols["_Z5setupv"],
        poll=symbols["_Z4loopv"],
        callbacks=[symbols[k] for k in IRQ.get(name, [])],
        operation=symbols["operation"],
        attach=symbols["attach"],
        translated=symbols["translated"],
        globals=[
            [symbols[k], 4 if name == "ConsumerControl" else 1]
            for k in FLAGS.get(name, [])
        ],
    )


def verify(row, directory=ROOT / "build/finite", output=OUT):
    name = row["name"]
    path = directory / name / "pair.elf"
    obj = extract(path, name, row["image"])
    d = output / name
    d.mkdir(parents=True, exist_ok=True)
    lifted = d / "binary.json"
    lifted.write_text(json.dumps(obj, separators=(",", ":")))
    report = subprocess.check_output(
        ["lean", "--run", HERE / "Survey.lean", lifted], text=True
    ).strip()
    states, edges, codes = report.split(" ", 2)
    print(name, states, edges, flush=True)
    # An empty template returns immediately already. Inject an illegal
    # instruction there, and an early return for each nonempty application.
    change = "0" if name == "ExampleTemplate" else "0x8067"
    test = d / "Check.lean"
    test.write_text(f"""import RV
open IOProof
def binary := (IOProof.read (include_str "binary.json")).getD default
theorem valid : verify binary {states} = true := by native_decide
theorem everyPrefix (n : Nat) : Agree (observe binary false) (observe binary true) n (start binary) :=
  allInteractions binary {states} valid n

-- Change the entry of translated(), with no change to C++.
def mutant := {{ binary with text := binary.text.set! ((binary.translated-65536)/4) {change} }}
theorem rejected : successors (observe mutant false) (observe mutant true) (start mutant) = none := by native_decide
#print axioms everyPrefix
""")
    subprocess.run(["lean", "-s", "262144", test], check=True)
    return dict(
        name=name,
        image=row["image"],
        lifted=sha(lifted.read_bytes()),
        states=int(states),
        edges=int(edges),
        codes=json.loads(codes),
        mutation_rejected=True,
    )


def main():
    items = json.loads((HERE.parent / "finite/pairs.json").read_bytes())
    if len(sys.argv) > 1:
        items = [r for r in items if r["name"] in sys.argv[1:]]
    with ThreadPoolExecutor(3) as workers:
        result = list(workers.map(verify, items))
    (OUT / "results.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
