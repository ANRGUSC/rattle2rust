#!/usr/bin/env python3
"""Check the original clause and connect its exported predicate to the C3 proof."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from antt2lean.source import module
from antt2lean.translate import ident, register, translate

name = "callerbridge"
relation = f"{name}.rel"
theorem = f"{name}.original_bound"
mapping = "OrigBridge.exact_predicate"
target = "OrigBridge.exported_caller_bound"
strong = "OrigBridge.strengthened_disagrees"
semantics = "OrigBridge.selected_math"
standalone = "OrigBridge.exported_lower_bound"

def run():
    out = Path(sys.argv[1]).resolve()
    for stale in ("antt-replay.json", "join.audit"):
        (out/stale).unlink(missing_ok=True)
    lean = os.environ.get("LEAN", "lean")
    upstream = Path(os.environ["RATTLE_DIR"]).resolve()/"antt"
    clause = (out/"original-clause.txt").read_text().strip()
    expr = re.fullmatch(r"ensures \{ (.+) \}", clause)
    if expr is None or expr[1] != "result ≤ row":
        raise ValueError("original postcondition missing or changed")
    text = f"""from Prim.Native.Nat use ℕ, ◌≤◌, ◌-◌
from native.Nat use le_refl, sub-le
from std.Bool use Bool, cond, true, false

abbrev pub rel : ℕ → Bool → ℕ → Type 0
rel row is_high result = {expr[1]}

pub original_bound : (row : ℕ) → (is_high : Bool) →
    rel row is_high (cond is_high (row - 1) row)
original_bound row true = sub-le row 1
original_bound row false = le_refl row
"""
    (out/"OriginalBound.antt").write_text(text)
    export = module(text, upstream, both=True, name=name)
    if relation not in export.items or theorem not in export.items:
        raise ValueError("checked export omitted original bound")
    if export.assumptions[relation] or export.assumptions[theorem]:
        raise ValueError("unexpected AnTT assumptions")
    # Local, named proof-lemma interpretations; Lean checks both target applications.
    # These do not claim a soundness theorem for the general translator.
    register("native.Nat", {"le_refl": "Nat.le_refl", "sub-le": "Nat.sub_le"})
    source, rows = translate(export, [relation, theorem], lean=lean)
    by_name = {r["name"]: r for r in rows}
    if by_name[relation]["status"] != "definition":
        raise ValueError(f"AnTT relation did not translate: {by_name[relation]}")
    term_def = re.search(rf"^def {ident(theorem)} .*?$", source, re.M)
    if (by_name[theorem]["status"] != "definition" or term_def is None
        or "Nat.le_refl" not in term_def[0] or "Nat.sub_le" not in term_def[0]
        or "@boolRec" not in term_def[0] or ":= by" in term_def[0]):
        raise ValueError("checked AnTT proof term was not emitted with both mapped lemmas")
    symbol = "Antt." + ident(relation)
    proof_symbol = "Antt." + ident(theorem)
    (out/"Exported.lean").write_text(source)
    (out/"Join.lean").write_text(f"""import Exported
import Caller
open RattleCaller
namespace OrigBridge

theorem exact_predicate (row result : W) (high : Bool) :
  {symbol} row.toNat high result.toNat ↔ result ≤ row := by
  rfl

theorem selected_math (high : Bool) (row : W) :
  (selected high row).toNat = cond high (row.toNat - 1) row.toNat := by
  cases high
  · rfl
  · by_cases hz : row = 0#32
    · subst row
      decide
    · have hn : row.toNat ≠ 0 := by
        intro h
        apply hz
        rw [BitVec.toNat_eq]
        exact h
      have one : (1#32 : W) ≤ row := by
        rw [BitVec.le_def]
        change 1 ≤ row.toNat
        omega
      have picked : selected true row = row - 1#32 := by
        unfold selected
        split
        · rfl
        · rename_i nh
          exact (nh ⟨rfl, hz⟩).elim
      rw [picked, BitVec.toNat_sub_of_le one]
      rfl

-- The same modular source proof is used by the larger shape runner's
-- lower_row symbol after its ten bytes are matched to Caller.code[24:].
theorem exported_lower_bound (high : Bool) (row result : W) (others : R)
  (h : evaluate code 6 24 (initHelper high row others) = some result) :
  {symbol} row.toNat high result.toNat := by
  rw [execute_lower] at h
  rw [← Option.some.inj h, selected_math]
  exact {proof_symbol} row.toNat high

theorem exported_caller_bound (same high : Bool) (row result : W) (others : R)
  (h : evaluate code 16 0 (init same high row others) = some result)
  (live : result ≠ 0xffffffff) :
  {symbol} row.toNat high result.toNat ∧ result < 2097152 := by
  rw [execute] at h
  split at h
  · rename_i gate
    rw [← Option.some.inj h]
    have carried := {proof_symbol} row.toNat high
    rw [← selected_math] at carried
    refine ⟨carried, ?_⟩
    change (selected high row).toNat ≤ row.toNat at carried
    have rowBound := gate.2
    rw [BitVec.lt_def] at rowBound ⊢
    exact Nat.lt_of_le_of_lt carried rowBound
  · exact (live (Option.some.inj h).symm).elim

theorem strengthened_disagrees : {symbol} 1 false 1 ∧ ¬ (1 < (1 : Nat)) := by
  exact ⟨Nat.le_refl _, Nat.lt_irrefl _⟩

#print axioms {mapping}
#print axioms {semantics}
#print axioms {target}
#print axioms {standalone}
#print axioms {strong}
end OrigBridge
""")
    env={**os.environ,"LEAN_PATH":str(out)+os.pathsep+os.environ.get("LEAN_PATH","")}
    for f in ("Caller", "Exported"):
        subprocess.run([lean,"-o",f"{f}.olean",f"{f}.lean"],cwd=out,env=env,check=True)
    checked = subprocess.run([lean,"Join.lean"],cwd=out,env=env,text=True,capture_output=True)
    audit=checked.stdout+checked.stderr
    if checked.returncode:
        raise RuntimeError(audit)
    (out/"join.audit").write_text(audit)
    allowed={"propext","Classical.choice","Quot.sound"}
    seen={}
    for line in audit.splitlines():
        match=re.fullmatch(r"'(OrigBridge\.\w+)' depends on axioms: \[([^\]]+)\]",line)
        if match:
            seen[match[1]]=set(x.strip() for x in match[2].split(","))
        else:
            closed=re.fullmatch(r"'(OrigBridge\.\w+)' does not depend on any axioms", line)
            if closed:
                seen[closed[1]]=set()
    if set(seen) != {mapping,semantics,standalone,target,strong} or any(s-allowed for s in seen.values()):
        raise ValueError(f"cross-language audit incomplete: {audit}")
    summary={"antt_both":True,"antt_export_sha256":export.digest,
             "original_clause_sha256":hashlib.sha256(clause.encode()).hexdigest(),
             "translations":rows,"lean_join_theorems":sorted(seen),
             "replayed_checked_local_term":True, "whole_crate_transport_claimed":False}
    (out/"antt-replay.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(audit,end="")

if __name__ == "__main__":
    run()
