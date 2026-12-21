"""Check receipt identities. Run reproduce.sh to regenerate the actual proofs."""
import json
from pathlib import Path
import sys
from producer import verify
from receipt import HERE, digest, reconstruct, require


def combine(producer, machine):
    front = verify(HERE, producer, checked=True)
    for suffix, expected in front["checked"]["steps"].items():
        require(digest(producer.parent / ("sample_integrator." + suffix)) == expected,
                "different upstream proof file " + suffix)
    for name, expected in front["inputs"].items():
        require(digest(producer.parent / Path(name).name) == expected, "different upstream input " + name)
    run = reconstruct(machine)
    saved = json.loads((machine / "receipt.json").read_bytes())
    marker = saved.pop("detachment_rejected")
    require(marker == "missing dependency Weighted.Loop.update_eq -> Weighted.Loop.weighted_iff"
            and marker in (machine / "Detached.audit").read_text() and saved == run, "stale C3 receipt")
    require(front["upstream"] == run["antt_revision"] and
            front["inputs"]["src/lib.rt"] == run["source"]["rattle"] == front["runs"]["original"]["source"]
            and front["inputs"]["proofs/Lib.antt"] == run["source"]["proof_input"],
            "mismatched source inputs")
    return dict(schema=1, producer_sha256=digest(producer / "producer.json"),
                machine_sha256=digest(machine / "receipt.json"), shared_source=run["source"]["rattle"],
                original_proof_objects=front["checked"], layouts=run["layouts"],
                scope="Common pinned source, two independent proof paths. No general Rattle semantics theorem.")


if __name__ == "__main__":
    producer, machine, output = map(Path, sys.argv[1:])
    output.write_text(json.dumps(combine(producer.resolve(), machine.resolve()), indent=2) + "\n")
