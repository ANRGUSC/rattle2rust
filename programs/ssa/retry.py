"""Bind the retry-loop study to both RV32IM texts and to the setup entry state."""

from pathlib import Path
from run import unpack
from elftools.elf.elffile import ELFFile
import hashlib, json, struct

HERE = Path(__file__).resolve().parent
D = HERE.parents[1] / "build/ssa/073"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def extract(side, expected, model):
    with (D / side).open("rb") as file:
        elf = ELFFile(file)
        symbols = elf.get_section_by_name(".symtab")

        def addr(k):
            syms = symbols.get_symbol_by_name(k)
            if len(syms) != 1:
                raise ValueError(k)
            return syms[0]["st_value"]

        code = b""
        for name in [".cpp", ".translated", ".text"]:
            s = elf.get_section_by_name(name)
            if s["sh_addr"] != 65536 + len(code):
                raise ValueError("non-contiguous code")
            if side.endswith(".isolated") and name == ".cpp":
                if any(s.data()):
                    raise ValueError("live C++")
            elif sha(s.data()) != expected[name]:
                raise ValueError("code changed")
            code += s.data()
        seg = elf.get_section_by_name(".rodata")
        offset = addr("r2r_symbols") - seg["sh_addr"]
        table = list(struct.unpack_from("<39I", seg.data(), offset))
        if len(model["symbols"]) != 39 or any(
            table[j] != addr(k)
            for j, k in enumerate(model["symbols"])
            if not k.startswith(".str")
        ):
            raise ValueError("symbol table")
        # The host constructor for each global String writes a zero-filled
        # 16-byte representation containing a pointer to the empty string.
        sections = [dict(base=seg["sh_addr"], bytes=list(seg.data()), writable=False)]
        for k in ["myName", "slaveName"]:
            sections.append(
                dict(
                    base=addr(k),
                    bytes=list(struct.pack("<4I", addr("zeros"), 0, 0, 0)),
                    writable=False,
                )
            )
        return (
            dict(
                text=[w for w, in struct.iter_unpack("<I", code)],
                sections=sections,
                setup=addr("_Z5setupv"),
                poll=addr("_Z4loopv"),
                callbacks=[],
                operation=addr("operation"),
                attach=addr("enter_service"),
                translated=addr("translated"),
                globals=[],
            ),
            table,
        )


def build():
    rec = json.loads((HERE / "dev-results.json").read_bytes())[72]
    raw = (D / "model.json").read_bytes()
    if rec["index"] != 73 or sha(raw) != rec["model"]:
        raise ValueError("wrong model")
    model = json.loads(raw)
    a, syms = extract("rv32im", rec["rv32im"]["text"], model)
    b, other = extract("rv32im.isolated", rec["rv32im"]["text"], model)
    if a["sections"] != b["sections"] or syms != other:
        raise ValueError("data mismatch")
    for side in ("c", "p"):
        raw = (D / ("rv32im." + side + "1")).read_bytes()
        if sha(raw) != rec["rv32im"]["results"][1]["trace"]:
            raise ValueError("trace drift")
        (snapshot,) = [dict(x[2]) for x in unpack(raw) if x[0] == "state" and x[1] == 0]
        for view in a["sections"][1:]:
            key = syms.index(view["base"])
            if list(struct.pack("<4I", *snapshot[key])) != view["bytes"]:
                raise ValueError("post-constructor state")
    abi = [[] for _ in syms]
    for s in model["services"].values():
        abi[s["id"]] = s["slots"]
    return dict(native=a, port=b, symbols=syms, widths=abi)


if __name__ == "__main__":
    obj = build()
    path = D / "retry.json"
    path.write_text(json.dumps(obj, separators=(",", ":")))
    if (
        sha(path.read_bytes())
        != "4ad4b4112b8c0e5e316e89ebb42cc998923fdd54e5ced50d79291c2e1125d814"
    ):
        raise ValueError("retry proof input changed")
    print("retry input", sha(path.read_bytes()))
