"""Instantiate the decoder/continuation theorem for the whole split."""

from collect import *
import struct


def certify(which):
    indices = select(which)
    rows = []
    for i in indices:
        for m in (0, 1):
            name = OUT / f"{i:03}" / f"ref{m}"
            tab = json.loads(name.with_suffix(".json").read_text())
            data = name.with_suffix(".bin").read_bytes()
            n = struct.unpack_from("<I", data)[0]
            if len(tab) != n:
                raise ValueError(name)
            for j, row in enumerate(tab):
                w = struct.unpack_from("<I", data, 8 + n * 8 + 132 + 65536 + 4 * j)[0]
                if [w, *struct.unpack_from("<II", data, 8 + 8 * j)] != row:
                    raise ValueError((name, j))
            rows.append(tab)
    path = OUT / (which + "-tables.json")
    path.write_text(json.dumps(rows, separators=(",", ":")))
    module = OUT / "Checked.lean"
    module.write_text(f"""import Image
open Image
def bank := include_str "{path.name}"
theorem certified : audit bank {len(rows)} = true := by native_decide
def applicationImages := allImages bank {len(rows)} certified
#print axioms applicationImages
""")
    subprocess.run(["lean", "-s", "65536", module], check=True)
    print(
        len(rows),
        "images",
        sum(map(len, rows)),
        "instructions",
        hashlib.sha256(path.read_bytes()).hexdigest(),
    )


if __name__ == "__main__":
    certify(sys.argv[1])
