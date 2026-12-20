#!/usr/bin/env python3
"""Generate the restricted compiler slice and the upstream shape fixture from pinned source."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

PIN = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
compiler = "rattle/compiler/"
opt = compiler + "backend/codegen/optimizing/"
files = {
    "copied": opt + "passes/simplify/src/walk/memory/copied.rt",
    "stores": opt + "passes/simplify/src/walk/memory/stores.rt",
    "memory": opt + "passes/simplify/src/walk/memory.rt",
    "operands": opt + "ir/mid_func/src/operand.rt",
    "lanes": opt + "ir/mid_func/src/lanes.rt",
    "places": opt + "passes/simplify/src/walk/lanes/places.rt",
    "values": opt + "passes/simplify/src/walk/tables/values.rt",
    "table": opt + "passes/simplify/src/walk/tables/value_table.rt",
    "dom": opt + "ir/mid_flow/src/dom.rt",
    "case": opt + "passes/simplify/tests/shapes/src/memory.rt",
    "fixture": opt + "passes/simplify/tests/shapes/src/lines.rt",
    "ids": opt + "ir/ids/src/lib.rt",
    "mid": opt + "ir/mid/src/lib.rt",
    "machine": compiler + "backend/x86/machine/src/lib.rt",
    "limits": compiler + "limits/optimizing/src/lib.rt",
    "word": "rattle/third_party/llvm/compiler/backend/codegen/optimizing/support/src/word.rt",
}
root, output = map(Path, sys.argv[1:3])
if subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip() != PIN:
    raise ValueError("wrong upstream revision")
# Read the pinned Git object, not possibly modified worktree files.
raw = {name: subprocess.check_output(["git", "-C", root, "show", f"{PIN}:{path}"])
       for name, path in files.items()}
texts = {name: content.decode() for name, content in raw.items()}
used = {}

def get(file, name, kind="fn"):
    content = texts[file]
    pattern = rf"^( *)(?:pub )?{kind} {name}\b[^\n]*"
    matches = list(re.finditer(pattern, content, re.M))
    if len(matches) != 1:
        raise ValueError(f"unexpected {file}:{name} declaration count {len(matches)}")
    m = matches[0]
    indent = m[1]
    finish = re.search(rf"^{indent}\}}\s*$", content[m.end():], re.M)
    if not finish:
        raise ValueError("missing declaration end")
    body = content[m.start():m.end()+finish.end()].rstrip()
    # Erase the Rattle-only verified metadata without altering the executable body.
    if kind == "fn" and not m[0].endswith("{"):
        opening = re.search(rf"^{indent}\{{$", body, re.M)
        if not opening:
            raise ValueError(f"missing body opening {name}")
        header = body[:opening.start()]
        clauses = re.search(r"^\s*(requires|ensures|decreases)\b", header, re.M)
        if clauses:
            body = header[:clauses.start()].rstrip() + "\n" + body[opening.start():]
    used[f"{file}:{name}"] = hashlib.sha256(body.encode()).hexdigest()
    return body

def all_functions(file, names):
    return "\n\n".join(get(file, name) for name in names.split())

def declarations(file, names):
    out=[]
    for name in names.split():
        for kind in ("struct","enum"):
            if re.search(rf"^(?:pub )?{kind} {name}\b",texts[file],re.M):
                body=get(file,name,kind)
                m=re.search(rf"^(#\[derive[^\n]+\])\n(?:pub )?{kind} {name}\b",texts[file],re.M)
                if m:
                    body=m[1]+"\n"+body
                out.append(body)
                break
        else:
            raise ValueError(f"missing type: {name}")
    return "\n\n".join(out)

def const(file, name):
    matches=re.findall(rf"^(?:pub )?const {name}\b[^\n]+;$",texts[file],re.M)
    if len(matches)!=1:
        raise ValueError(f"missing upstream constant {name}")
    used[f"{file}:{name}"]=hashlib.sha256(matches[0].encode()).hexdigest()
    return matches[0]

suite=get("case","copied_words")
for expected in (
    "copy_after_key(&mut r.f, 32, 0, 8, Read::Never);",
    "for key in [0, 8]",
    "copy_after_key(&mut r.f, 32, key, 8, Read::Never);",
    "[(16, Read::Never), (8, Read::Before), (8, Read::After)]",
    "copy_after_key(&mut r.f, 0, 0, 8, Read::Never);",
):
    if expected not in suite:
        raise ValueError(f"missing upstream shape case: {expected}")

pieces = [
    "// Generated from pinned upstream Apache-2.0 Rattle; see source-custody.json.",
    "\n".join(const("limits", n) for n in ("INSTRUCTIONS","REGISTER_BITS","REGISTERS","VALUE_BITS")),
    "\n".join(const("table", n) for n in ("ENTRIES","HALF_LINK","PARTS")),
    const("stores","MAX_WORDS"), const("copied","MAX_AHEAD"),
    "mod word {\n" + get("word","unsigned") + "\n}",
    declarations("machine", "Width Size Float FloatUn Scale"),
    declarations("ids", "FnId Label Run Class"),
    declarations("mid", "Reg Operand Base Index Addr BinOp DivOp UnOp Cond FloatOp FloatCond LaneOp VectorOp ThreeOp Both BlockOp LaneSet Test Work Lengths Inst"),
    declarations("copied", "Pair"),
    declarations("case", "Read"),
    all_functions("operands", "reg same same_base same_index same_start same_addr"),
    "mod lanes { use super::*;\n" + get("lanes","is_empty") + "\n}",
    all_functions("stores", "words_below row_of").replace("mid::Reg", "Reg"),
    get("values","def"),
    get("memory","key_of"),
    all_functions("table", "part_of_hash mix mix_addr"),
    "impl Dom {\n" + get("dom","dominates") + "\n}",
    "impl Places {\n" + get("places","load_of") + "\n}",
    "impl Table {\n" + all_functions("table","clear may_hold note first_row find find_from first_valid add_by bucket") + "\n}",
    all_functions("copied", "line loaded store_both is_in_test is_in_address reads are_only_copied"),
    "#[inline(never)]\n#[unsafe(no_mangle)]\n" + get("copied","is_pair"),
    "#[inline(never)]\n#[unsafe(no_mangle)]\n" + get("copied","was_loaded_alone"),
    "#[inline(never)]\n#[unsafe(no_mangle)]\n" + get("copied","is_parted"),
    all_functions("fixture", "set bin at load store"),
    get("case","copy_after_key"),
]
# The extracted low-level body calls the same separately bound Rust symbol as Caller.lean.
(output/"generated.rs").write_text("\n\n".join(pieces)+"\n")
(output/"source-custody.json").write_text(json.dumps({
    "pin":PIN,
    "files":{files[n]:hashlib.sha256(body).hexdigest() for n,body in raw.items()},
    "selected_fragments_after_contract_erasure":used,
},indent=2)+"\n")
