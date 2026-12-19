"""Optional oracle using the pinned Anthropic AnTT file and statement parsers."""

import json, os, subprocess
from pathlib import Path
from .build import command, demand
from .proof import ROOT

PROGRAM = """from Rattle.syntax.specs.Ast use Ast, Sort
use Rattle.syntax.specs.Grammar as G
from std.Option use some, none
from std.Bool use Bool, true, false
from std.List use [], ◌∷◌
from Prim.Native.Nat use zero, suc, ℕ
from Rattle.base.specs.Text use Text

abbrev pub valid : Ast (Sort.many Sort.item) → Bool
valid Ast.nil = true
valid (Ast.cons (Ast.declared _ _ _ (Ast.function_item _ _ _ _ _ _ _ (some input))) rest) =
  elim (G.body input) [ none ↦ false | some _ ↦ valid rest ]
valid _ = false

abbrev pub accepted : Text → Bool
accepted t = elim (G.file t) [ none ↦ false | some items ↦ valid items ]

abbrev pub value : Bool
value = accepted [ BYTES ]
"""


def grammar(source, folder):
    rt = Path(os.environ.get("RATTLE_DIR", ROOT.parent / "rattle")).resolve()
    demand(
        command(["git", "rev-parse", "HEAD"], rt).strip()
        == (ROOT / "pins.env").read_text().splitlines()[0].split("=")[1],
        "Rattle pin",
    )
    ref = rt / "rattle/reference"
    cfg = json.loads((ref / "antt-project.json").read_text())
    cfg["name"] = "RattleCheck"
    cfg["mounts"] = {k: str((ref / v).resolve()) for k, v in cfg["mounts"].items()}
    (folder / "src").mkdir(exist_ok=True, parents=True)
    (folder / "antt-project.json").write_text(json.dumps(cfg))
    src = folder / "src/Lib.antt"
    src.write_text(PROGRAM.replace("BYTES", ", ".join(map(str, source.encode()))))
    tool = os.environ.get("ANTT", rt / "antt/target/release/antt")
    out = command(
        [tool, "nf", "--whole", "--step-limit", "40000000000", "src/Lib.antt", "value"],
        folder,
        240,
    )
    demand(out.strip() in ("true", "Bool.true"), "AnTT grammar refused: " + out)
    return out.strip()
