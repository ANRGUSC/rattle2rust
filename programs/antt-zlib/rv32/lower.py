"""Specialized executable-source projection for the pinned Rattle lean-zip variant."""
import hashlib
import json
from pathlib import Path
import re


REV = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
HERE = Path(__file__).resolve().parent
CRATES = {
    "bytes": "examples/zlib/bytes",
    "common": "examples/zlib/common",
    "checksum": "third_party/adler2/checksum",
    **{name: "third_party/lean-zip/" + name for name in (
        "lean_blocks", "lean_matches", "lean_optimal", "lean_inflate", "lean_deflate")},
    "codec": "examples/zlib/variants/lean_zip",
    "zip": "examples/zlib/zip",
    "app": "examples/zlib/round_trip",
}


def need(test, reason):
    if not test:
        raise ValueError(reason)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def erase(src):
    """Remove only proof syntax and the optional x86 assembly, keeping its source fallback."""
    pattern = re.compile(r'(?m)^[ \t]*(?:(?:ensures|requires|ghost|prove!)[^\n{]*|'
                         r'impl[^\n{]* Model for [^\n{]*|for "x86-64-[^"]+" )\{')
    while match := pattern.search(src):
        end = match.end()
        depth = 1
        while depth:
            depth += (src[end] == "{") - (src[end] == "}")
            end += 1
        if end < len(src) and src[end] in ";,":
            end += 1
        src = src[:match.start()] + src[end:]
    src = re.sub(r'(?m)^#!\[total\]|^#\[derive\(Drop\)\]|^use core::marker::Model;', '', src)
    return src.replace("asm fn block(", "fn block(")


def project(root, out):
    # Source archives and Git checkouts are both supported by the exact file ledger.
    hashes = {}

    def module(name, path):
        hashes[str(path.relative_to(root))] = sha(path)
        src = path.read_text()
        if name == "app":
            src = src[:src.index("fn main()")]
            src = src.replace("fn round_trip(", "pub fn round_trip(")
            src = src.replace("fn comes_back(", "pub fn comes_back(")
        src = src.replace("crate::", "crate::" + name + "::")
        if name == "lean_matches" and path.name == "greedy.rt":
            # Instrument the unique direct-search heads allocation without replacing it.
            site = "(Tokens::new(data), vec![0; SLOTS], 0)"
            need(src.count(site) == 1, "missing direct search allocation")
            marked = "{ unsafe { crate::mark_heads(SLOTS, core::mem::size_of::<u32>()) }; vec![0; SLOTS] }"
            src = src.replace(site, site.replace("vec![0; SLOTS]", marked))
        src = erase(src).replace("//!", "//")
        src = src.replace("use core::slice::chunk_at_mut;", "use crate::chunk_at_mut;")
        src = src.replace("use core::simd::prelude::{SimdPartialEq, u8x16, u8x32};",
                          "use crate::{u8x16, u8x32};")
        src = src.replace("use std::vec::Zeroable;", "").replace("Zeroable + Copy", "Default + Copy")
        src = src.replace("all.extend_zeroed(len);", "all.resize(len, T::default());")
        src = src.replace("Vec::zeroed(", "zero_bytes(")
        # Retain crate boundaries as modules in a single no_std binary.
        imports = [k for k in CRATES if k != name and re.search(r"\b" + k + r"::", src)]
        prefix = "use alloc::{boxed::Box, vec, vec::Vec}; use crate::zero_bytes;\n"
        prefix += "".join(f"use crate::{k};\n" for k in imports)
        src = re.sub(r"(?m)^mod (\w+);", lambda m: "mod " + m[1] + "{\n" +
                     module(name, path.with_name(m[1] + ".rt")) + "}\n", src)
        return prefix + src

    body = "".join(f"mod {name} {{\n" + module(name, root / folder / "src" /
                   ("main.rt" if name == "app" else "lib.rt")) + "}\n" for name, folder in CRATES.items())
    (out / "codec.rs").write_text(body)
    (out / "sources.json").write_text(json.dumps(hashes, indent=2, sort_keys=True) + "\n")
    need(sha(out / "sources.json") == "847ae5f0faa064eb0d23311be4a787b22a28060c5f289c4d8d1cc3245e171d90",
         "source files differ from pinned upstream " + REV)
    need(sha(out / "codec.rs") == "6f09674d366b9a94256ce63729edbac1a618b36d963e41c7a6e74306cab1274f",
         "projection changed")
    return hashes
