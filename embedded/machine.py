"""Cross-check linked Rattle state updates using RV2Lean and a bit-vector simulator."""

import hashlib, json
from elftools.elf.elffile import ELFFile
from fields import HERE, OUT
from r2r.proof import prepare
from r2r.front import demand
from r2r.contract_study import run_lean


def linked(exe, name):
    with exe.open("rb") as fp:
        e = ELFFile(fp)
        (sym,) = e.get_section_by_name(".symtab").get_symbol_by_name("r2r_" + name)
        s = e.get_section(sym["st_shndx"])
        addr = sym["st_value"]
        start = addr - s["sh_addr"]
        return (
            addr,
            addr,
            s["sh_offset"] + start,
            s.data()[start : start + sym["st_size"]],
        )


def decode(lift, executable, name, arch):
    image = linked(executable, name)
    base, entry, off, raw = image
    offsets = []
    pos = 0
    while pos < len(raw):
        offsets.append(pos)
        pos += 4 if raw[pos] & 3 == 3 else 2
    demand(pos == len(raw), "partial instruction")
    program = lift.decode(raw, base, offsets if arch.endswith("c") else None)
    tag = "App_" + name + "_" + arch
    src = lift.generate(executable.read_bytes(), tag, selection=image, state_only=True)
    return (
        tag,
        src,
        [(pos, op.op, *op.args) for pos, op in zip(offsets, program, strict=True)],
    )


def generate():
    lift = prepare()
    sources = ["import RV2Lean.Rules"]
    goals = []
    programs = {}
    rows = json.loads((OUT / "apps.json").read_text())
    demand(rows == json.loads((HERE / "apps.json").read_text()), "app ledger drift")
    for row in rows:
        name, arch = row["app"], row["arch"]
        exe = OUT / arch / name / (name + ".elf")
        demand(
            hashlib.sha256(exe.read_bytes()).hexdigest() == row["elf_sha256"], "digest"
        )
        tag, src, program = decode(lift, exe, name, arch)
        print(tag, len(program), flush=True)
        programs[tag] = program
        sources.append(
            src.replace("import RV2Lean.Rules", "")
            + "\n#print axioms "
            + tag
            + ".correspondence\n"
        )
        goals.append(tag + ".correspondence")
    path = OUT / "Transitions.lean"
    path.write_text("\n".join(sources))
    print(run_lean(path, goals))
    (OUT / "decoded.json").write_text(json.dumps(programs))
    return programs


if __name__ == "__main__":
    generate()
