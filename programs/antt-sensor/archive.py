"""Replay the private evidence archive against the reviewed checkout."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from combine import combine
from offline import replay
from receipt import HERE, require

ARCHIVE = "0639e809be922ae53d5bfad4ef89ef688274737604a32c976b78b3ed00ede7fa"


def restore(path, root):
    with path.open("rb") as handle:
        require(sha256(handle.read()).hexdigest() == ARCHIVE, "unexpected archive digest")
        with ZipFile(handle) as z:
            for key, record in json.loads(z.read("index.json")).items():
                dest = (root / key).resolve()
                require(dest.is_relative_to(root), "invalid output")
                if "repo" in record:
                    source = (HERE.parent / record["repo"]).resolve()
                    require(source.is_relative_to(HERE.parent), "invalid checkout input")
                    data = source.read_bytes()
                else:
                    data = z.read(record["blob"])
                    require(sha256(data).hexdigest() == record["blob"], "damaged input")
                dest.parent.mkdir(parents=True, exist_ok=True)
                with dest.open("xb") as f:
                    f.write(data)


def verify_archive(path):
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        restore(path, root)
        machine = root / "machine"
        record = combine(root / "production/producer", machine)
        require(record == json.loads((HERE / "observed/combined.json").read_bytes()),
                "different combined evidence")
        replay(machine)
        print("Original proof objects and both machine proofs match the recorded source.")


if __name__ == "__main__":
    verify_archive(Path(sys.argv[1]))
