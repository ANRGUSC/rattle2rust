"""Bind the instruction scheduler to the unchanged sketch objects and their imports."""

import hashlib
import json
from pathlib import Path
import struct
import subprocess
from elftools.elf.elffile import ELFFile
from collect import HERE, OUT, ROWS
from translate import translate
from symbolic import FORMS


def sha(data):
    return hashlib.sha256(data).hexdigest()


def extract(i, ready):
    d = OUT / f"{i:03}"
    binary = d / "ref2"
    table, mem, first, limit, stop = translate(binary)
    if sha(mem[65536:stop]) != ready["code_sha256"] or i != ready["index"]:
        raise ValueError("ELF mismatch")
    acts = b"".join(struct.pack("<II", e, k) for _, e, k in table)
    if sha(acts) != ready["translation_sha256"]:
        raise ValueError("translation mismatch")
    # Check that every actual encoding meets the side conditions in symbolic.py.
    for _, e, k in table:
        op = (e >> 15) & 63
        if (op, bool(e >> 21)) not in FORMS or e >= 1 << 22 or k >= 1 << 32:
            raise ValueError((i, e, k))
        if (19 <= op <= 24 or op >= 30) and e & 31:
            raise ValueError("invalid destination")
    with binary.open("rb") as f:
        symbols = ELFFile(f).get_section_by_name(".symtab")
        entries = [
            dict(pc=s["st_value"], name=s.name)
            for s in symbols.iter_symbols()
            if s["st_info"]["type"] == "STT_FUNC" and first <= s["st_value"] < limit
        ]
        names = json.loads((d / "imports.json").read_text())
        # Treat the tiny assembly library itself as part of the host.
        names += ["memcpy", "memmove", "memset", "strlen", "empty_callback"]
        imports = []
        for n in names:
            (sym,) = symbols.get_symbol_by_name(n)
            imports.append(dict(pc=sym["st_value"], name=n))
        if i == 23:
            (handle,) = symbols.get_symbol_by_name("QueueHandle")
            (d / "queue.json").write_text(
                json.dumps(
                    dict(
                        handle=handle["st_value"],
                        initial=[
                            [j, w]
                            for j, (w,) in enumerate(struct.iter_unpack("<I", mem))
                            if w
                        ],
                    )
                )
            )
    obj = dict(
        code=table,
        first=first,
        limit=limit,
        entries=sorted(entries, key=lambda s: (s["pc"], s["name"])),
        imports=imports,
    )
    data = json.dumps(obj, separators=(",", ":")).encode()
    (d / "app.json").write_bytes(data)
    return obj, dict(
        index=i,
        blob=ROWS[i - 1]["blob"],
        functions=len(entries),
        imports=len(imports) - 5,
        words=(limit - first) // 4,
        sha256=sha(data),
    )


if __name__ == "__main__":
    ready = json.loads((HERE / "ready.json").read_bytes())
    apps, report = zip(*(extract(i, r) for i, r in enumerate(ready, 1)), strict=True)
    if len(apps) != 100:
        raise ValueError("incomplete")
    (OUT / "apps.json").write_text(json.dumps(apps, separators=(",", ":")))
    path = OUT / "Migration.lean"
    path.write_text("""import Open
open OpenApp
def src := include_str "apps.json"
theorem ready : checked src = true := by native_decide
def certified {D I O : Type} := allApps (D := D) (I := I) (O := O) src ready
#print axioms certified
""")
    subprocess.run(["lean", "-s", "65536", path], check=True)
    (OUT / "open.json").write_text(json.dumps(report, indent=2) + "\n")
    print(
        len(apps),
        "sketches",
        sum(r["words"] for r in report),
        "words",
        sum(r["functions"] for r in report),
        "functions",
    )
