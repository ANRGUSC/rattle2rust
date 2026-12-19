"""Recover declarations with crate context from Git objects, not just test snippets."""

from pathlib import Path
import hashlib, os, re, json, subprocess
from .contracts import elaborate, require
from r2r.front import parse

ROOT = Path(__file__).resolve().parents[2]
PIN = (ROOT / "pins.env").read_text().splitlines()[0].split("=")[1]
REPO = Path(os.environ.get("RATTLE_DIR", ROOT.parent / "rattle")).resolve()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=REPO)


def blob(path):
    return git("show", PIN + ":rattle/" + str(path)).decode("utf-8")


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def context(path):
    p = Path(path)
    if path.startswith("library/third_party/rust/std/src/"):
        alias = Path("library/std/src") / p.relative_to(
            "library/third_party/rust/std/src"
        )
        target = blob(alias)
        require(
            os.path.normpath(alias.parent / target) == path, "wrong std module alias"
        )
        p = alias
    base = next(d for d in p.parents if d.name == "src")
    entry = base / ("main.rt" if p.name == "main.rt" else "lib.rt")
    root = blob(entry)
    attrs = re.findall(r"^#!\[([^\n]+)\]", root, re.M)
    require(
        set(attrs)
        <= {"total", "total(derives)", "never_panics", 'targets("x86_64-linux")'},
        "unsupported crate attributes",
    )
    require(not ("total" in attrs and "never_panics" in attrs), "conflicting defaults")
    mode = (
        "total"
        if "total" in attrs
        else "noPanic" if "never_panics" in attrs else "partial"
    )
    return dict(
        crate=str(entry),
        crate_sha256=digest(root),
        module=str(p),
        attributes=attrs,
        mode=mode,
    )


def suite():
    require(git("rev-parse", "HEAD").decode().strip() == PIN, "Rattle version mismatch")
    items = []
    for split in ["external", "expanded"]:
        rows = json.loads((ROOT / "results" / (split + ".json")).read_text())["rows"]
        for row in rows:
            if not row["translated"] or "ensures" not in row["source"]:
                continue
            path, line = row["family"].split(":")
            file = blob(path)
            lines = file.splitlines(keepends=True)
            start = int(line) - 1
            require(
                not "".join(lines[:start]).rstrip().endswith("]"),
                "unaccounted function attribute",
            )
            chunk = "".join(lines[start:])
            end = chunk.index("\n}") + 2
            src = chunk[:end]
            require(src == row["source"], "source drift " + path)
            (fn,) = parse(src)
            require(fn.name == row["name"] and not fn.attrs, "unexpected declaration")
            meta = context(path)
            binding = elaborate(fn, src, meta["mode"])
            require(binding.raw("ensures"), "postcondition missing")
            meta.update(
                location=row["family"],
                file_sha256=digest(file),
                source_sha256=digest(src),
                split=split,
            )
            items.append((binding, meta))
    require(
        len(items) == len(set(b.name for b, m in items)) == 14, "study cohort changed"
    )
    return items


def prelude():
    """Check the upstream origins of the operators imported into the clause proofs."""
    name = "logic/generated/src/Prelude.antt"
    src = blob(name)
    imports = {
        "Prim.Native.Nat": ["ℕ", "◌%◌", "◌*◌", "◌+◌", "◌-◌", "◌/◌", "◌<◌", "◌≤◌"],
        "std.Bool": ["Bool", "cond", "false", "not", "true"],
        "native.Bool": ["eqb"],
        "std.Path": ["◌≡◌"],
        "std.Logic": ["◌↔◌"],
    }
    for mod, names in imports.items():
        line = re.search(
            r"^pub from " + re.escape(mod) + r" use ([^\n]+)$",
            src.replace("use\n    ", "use "),
            re.M,
        )
        require(
            line and set(names) <= set(line[1].split(", ")),
            "prelude import drift " + mod,
        )
    return dict(path=name, sha256=digest(src), imports=imports)
