"""Create a deterministic companion archive for the whole-program experiments."""

from fields import OUT
import json, zipfile
from r2r.front import demand
from hashlib import sha256


def package():
    rows = json.loads((OUT / "apps.json").read_text())
    demand(len(rows) == 10, "expected all applications")
    with zipfile.ZipFile(OUT / "applications.zip", "w") as z:

        def add(path):
            p = OUT / path
            entry = zipfile.ZipInfo(str(path))
            entry.external_attr = (0o100755 if p.suffix == ".elf" else 0o100644) << 16
            z.writestr(entry, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED)

        for file in [
            "apps.json",
            "checks.json",
            "decoded.json",
            "Transitions.lean",
            "Transitions.audit",
        ]:
            add(file)
        for row in rows:
            name = row["app"]
            prefix = row["arch"] + "/" + name + "/"
            elf = prefix + name + ".elf"
            demand(
                sha256((OUT / elf).read_bytes()).hexdigest() == row["elf_sha256"], elf
            )
            add(elf)
            add(prefix + "app.rs")


if __name__ == "__main__":
    package()
