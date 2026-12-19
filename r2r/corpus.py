"""Deterministic generator and independent upstream inventory. Families are analysis units."""

from pathlib import Path
import re, hashlib
from .proof import ROOT
import os


def programs():
    expressions = [
        "x.wrapping_add(y).wrapping_mul(z)",
        "x.wrapping_mul(y).wrapping_add(z)",
        "if x < y { y } else { x }",
        "if x < y { x } else { y }",
        "x ^ (y & z)",
        "x | (y ^ z)",
        "x.wrapping_sub(y).wrapping_add(z)",
        "if x == y { z } else { x }",
        "x.wrapping_mul(y) ^ z",
        "x & (y | z)",
        "x.wrapping_add(y) ^ z",
        "x.wrapping_mul(y).wrapping_mul(z)",
        "x.wrapping_add(y).wrapping_add(z)",
        "x ^ y ^ z",
        "x | y | z",
        "x & y & z",
    ]
    for i, e in enumerate(expressions):
        yield "basis", f"pub fn basic{i}(x: u32, y: u32, z: u32) -> u32 {{ {e} }}"
    for i, x in enumerate(
        [
            "x",
            "x.wrapping_add(y)",
            "x.wrapping_mul(z)",
            "x.wrapping_sub(z)",
            "x ^ y",
            "x | z",
            "x & y",
            "x.rotate_right(7)",
        ]
    ):
        for j, y in enumerate(
            [
                "z",
                "y",
                "y.wrapping_mul(z)",
                "z.wrapping_sub(y)",
                "y.rotate_left(11)",
                "y ^ z",
                "y & z",
                "y | z",
            ]
        ):
            for k, template in enumerate(
                [
                    "A.wrapping_mul(B)",
                    "A.wrapping_add(B)",
                    "A.wrapping_sub(B)",
                    "A ^ B",
                    "A | B",
                    "A & B",
                    "if A < B { A } else { B }",
                    "if A < B { B } else { A }",
                    "A.wrapping_shr(B)",
                    "A.rotate_left(B)",
                    "A.wrapping_shl(B)",
                    "A.rotate_right(B)",
                    "A.saturating_add(B)",
                    "A.saturating_sub(B)",
                    "A.abs_diff(B)",
                    "if A == B { z } else { x }",
                ]
            ):
                # Report identical binaries separately.
                e = template.replace("A", "(" + x + ")").replace("B", "(" + y + ")")
                yield "compose" + str(
                    k
                ), f"pub fn k{i}_{j}_{k}(x: u32, y: u32, z: u32) -> u32 {{ {e} }}"


def upstream(split):
    rt = Path(os.environ.get("RATTLE_DIR", ROOT.parent / "rattle")) / "rattle"
    from .build import command
    from .front import demand

    pin = (ROOT / "pins.env").read_text().splitlines()[0].split("=")[1]
    demand(
        rt.is_dir() and command(["git", "rev-parse", "HEAD"], rt.parent).strip() == pin,
        "Expected pinned Rattle checkout in ../rattle",
    )
    demand(
        not command(["git", "status", "--porcelain"], rt.parent).strip(),
        "Rattle checkout must be clean",
    )
    dirs = ["compiler"] if split == "held" else ["library", "examples", "tests"]
    # Isolated declarations only. These are fragments, never a claim about the crate.
    for d in dirs:
        for path in sorted((rt / d).rglob("*.rt")):
            if path.is_symlink() or "errors" in path.parts or "dialect" in path.parts:
                continue
            text = path.read_text(errors="replace")
            if "#![dialect(" in text or "$" in text:
                continue
            for m in re.finditer(
                r"(?m)^(?:(?:#\[(?:inline(?:\(always\))?|total)\])\s*\n)*(?:pub )?(?:const )?fn \w+\(\s*\w+:\s*(?:u32|bool)(?:,\s*\w+:\s*(?:u32|bool)){0,2}\s*\)\s*->\s*(?:u32|bool)\b",
                text,
            ):
                start = m.start()
                if text[:start].rstrip().endswith("]"):
                    continue
                end = text.find("\n}", m.end())
                if end < 0:
                    continue
                snippet = text[start : end + 2]
                if "\nfn " in snippet or "\npub fn " in snippet:
                    continue
                yield f"{path.relative_to(rt)}:{text[:start].count(chr(10))+1}", snippet


def challenge():
    # These tasks use unseen family templates, not new parameter values from training.
    for i in range(1, 17):
        for n, e in [
            (
                "debounce",
                f"if x < {i} {{ y }} else {{ if x > {i+32} {{ z }} else {{ x }} }}",
            ),
            ("packet_field", f"(x >> {i}) & {(1<<i)-1}"),
            ("clipped", f"x.saturating_sub({i}).min(y.saturating_add(z))"),
            (
                "fir3",
                f"let taps = [x, y, z]; let mut t = 0; for j in 0..3 {{ t = t.wrapping_mul({i+2}).wrapping_add(taps[j]); }} t",
            ),
            ("lookup", f"match x {{ {i} => y, {i+16} => z, _ => 0, }}"),
            ("halfway", f"x.midpoint(y).wrapping_add(z >> {i})"),
        ]:
            yield n, f"pub fn {n}_{i}(x: u32, y: u32, z: u32) -> u32 {{ {e} }}"
