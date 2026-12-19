"""Certificates against Rattle's upstream grammar on the exact declaration bytes."""

import re
from contracts.core import N
from .suite import REPO, blob, digest
from .contracts import require

HEADER = """from Rattle.syntax.specs.Ast use Ast, Sort, Modifiers, no_modifiers
use Rattle.syntax.specs.Grammar as G
from std.Option use Option, some, none
from std.Bool use false
from std.List use [], ◌∷◌
from Rattle.base.specs.Text use Text
from std.Path use refl, ◌≡◌

abbrev pub extract : Option (Ast (Sort.many Sort.item)) → Option (Modifiers × Text × Ast (Sort.many Sort.parameter) × Ast (Sort.maybe Sort.type) × Ast (Sort.many Sort.clause))
extract (some (Ast.cons (Ast.declared Ast.nil _ mods (Ast.function_item none name Ast.nil args ret Ast.nil clauses (some input))) Ast.nil)) =
  elim (G.body input) [ none ↦ none | some _ ↦ some (mods, name, args, ret, clauses) ]
extract _ = none

"""


def bs(t):
    return "[ " + ", ".join(map(str, t.encode())) + " ]"


def path_term(t):
    return f"(Ast.plain_path (Ast.cons (Ast.plain_segment {bs(t)} Ast.nil) Ast.nil))"


def type_term(t):
    return f"(Ast.some (Ast.named_type {path_term('u32' if t == N else 'bool')}))"


def extraction(b, m, opens):
    path, line = m["location"].split(":")
    text = "".join(blob(path).splitlines(keepends=True)[int(line) - 1 :])
    text = text[: text.index("\n}") + 2]
    require(digest(text) == m["source_sha256"], "wrong source bytes")
    args = "Ast.nil"
    for n, t in reversed(list(zip(b.args, b.contract.inputs))):
        args = f"(Ast.cons (Ast.pattern_parameter (Ast.path_pattern {path_term(n)}) {type_term(t)}) {args})"
    clauses = "Ast.nil"
    for keyword, clause in reversed(b.clauses):
        clauses = f"(Ast.cons (Ast.contract_clause {bs(keyword)} false none {bs('{ '+clause+' }')}) {clauses})"
    return f"""abbrev pub {b.name}_source : Text
{b.name}_source = {bs(text)}

pub {b.name}_extracted : extract (G.file {b.name}_source) ≡
  some (no_modifiers, {bs(b.name)}, {args}, {type_term(b.contract.result)}, {clauses})
unfolding {opens}
{b.name}_extracted = refl

"""


def render(items):
    # Only definitions explicitly marked unfoldable by the pinned grammar.
    source_dir = REPO / "rattle/reference/mounts/syntax/src"
    imports = []
    names = []
    for path in sorted(source_dir.rglob("*.antt")):
        mod = ".".join(path.relative_to(source_dir).with_suffix("").parts)
        keys = re.findall(r"^\s*unfoldable pub (\S+) :", path.read_text(), re.M)
        if not keys:
            continue
        alias = "G" if mod == "Grammar" else "X" + mod.replace(".", "")
        if alias != "G":
            imports.append("use Rattle.syntax.specs." + mod + " as " + alias)
        names.extend(alias + "." + n for n in keys)
    return (
        "\n".join(imports)
        + "\n"
        + HEADER
        + "".join(extraction(b, m, " ".join(names)) for b, m in items)
    ).rstrip() + "\n"
