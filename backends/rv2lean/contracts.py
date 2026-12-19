"""Compose a predicate equivalence with an already checked, byte-specific RV2Lean proof."""

import re
from contracts.core import B, N
from contracts.lean import declarations


def predicate(c, n, side):
    args = [
        "(decide (" + v + ".val = 1))" if t == B else v + ".val"
        for v, t in zip("xyz", c.inputs)
    ]
    if side == "relation":
        args.insert(0, "(decide (v = 1))" if c.result == B else "v")
    return n + "_" + side + " " + " ".join(args)


def conjunction(parts):
    return " ∧ ".join("(" + p + ")" for p in parts) or "True"


def attach(b, name, certificate, override=None):
    # Read the legacy goal directly, independently of the new contract parser.
    c = override or b.contract
    legacy = certificate.split("theorem satisfies (x y z : WordR) (s : State)", 1)[1]
    binders, goal = legacy.split(" :\n    ∃ v, ", 1)
    machine, post = goal.split(" := by", 1)[0].split(" ∧ ", 1)
    pre = re.findall(r"\(h\d+ : (.*?)(?=\) \(h\d+ : |\)$)", binders.strip())
    if len(pre) != binders.count(" : "):
        raise ValueError("unsupported proof binder")
    abi = [v + ".val < 2" for v, t in zip("xyz", c.inputs) if t == B]
    source_pre = conjunction(pre)
    domain = conjunction(abi + [predicate(c, b.name, "domain")])
    relation = predicate(c, b.name, "relation")
    alt_domain = conjunction(abi + [predicate(c, b.name, "domain_model m")])
    alt_post = relation.replace("_relation ", "_relation_model m ")
    rec_domain = alt_domain.replace("_model m ", "_model r.scalar ")
    rec_post = alt_post.replace("_model m ", "_model r.scalar ")
    bound = "2" if c.result == B else "2^32"
    mode = {"noPanic": "noPanic", "partial": "partialRun", "total": "totalRun"}[c.mode]
    args = " ".join("h" + str(i) for i in range(len(pre)))
    destruct = ""
    if len(pre) > 1:
        destruct = "  obtain ⟨" + ", ".join(args.split()) + "⟩ := legacyPre\n"
    elif pre:
        destruct = "  have h0 := legacyPre\n"
    # Use the actual legacy postcondition proof, specialized to its returned witness.
    body = legacy.split("  unfold source\n", 1)[1].split("#print axioms", 1)[0].strip()
    if not body.startswith("first | rfl | exact swapped x"):
        raise ValueError("unrecognized legacy proof")
    intro = "(x y z : WordR)"
    unfold = (
        "rw ["
        + b.name
        + "_relation_reflects]\n  simp [holds, number, flagValue, Portable.not, eqb, "
        + b.name
        + "_relation_tree]"
    )
    splits = "; ".join(
        f"by_cases e{i} : {v}.val = 1"
        for i, (v, t) in enumerate(zip("xyz", c.inputs))
        if t == B
    )
    more = (
        "  all_goals by_cases hx : x.val = 1 <;> by_cases hy : y.val = 1 <;> simp_all"
        if splits
        else ""
    )
    text = f"""
namespace {name}
{declarations(b.name,c)}
def inputDomain {intro} : Prop := {domain}
def outputRelation {intro} (v : Nat) : Prop := {relation}

theorem domainEquivalent {intro} :
    inputDomain x y z ↔ ({source_pre}) := by
  simp [inputDomain, {b.name}_domain, {b.name}_domain_tree, accept, number, flagValue, eqb, beq, ltb, leb, Portable.not]

theorem relationEquivalent {intro} (v : Nat) (hv : v < {bound}) :
    outputRelation x y z v ↔ {post} := by
  unfold outputRelation
  {unfold}
{more}
  all_goals first | rfl | ((repeat' first | split) <;> simp_all <;> omega) | omega

theorem portableCorrect {intro} (s : State) (input : inputDomain x y z) :
    ∃ v, {machine} ∧ v < {bound} ∧
      outputRelation x y z v := by
  have legacyPre := (domainEquivalent x y z).mp input
{destruct}  have hpost : ∀ v, v = source x y z → {post} := by
    intro v h
    subst v
    unfold source
    {body}
  have eqPost := hpost _ rfl
  have bounded : source x y z < {bound} := by
    first
      | (unfold source; (repeat' first | split) <;> omega)
      | ((repeat' first | split at eqPost) <;> omega)
      | omega
  exact ⟨source x y z, application x y z s {args}, bounded,
    (relationEquivalent x y z _ bounded).mpr eqPost⟩

theorem modelDomain (m : ScalarModel) {intro} :
    ({alt_domain}) ↔ ({source_pre}) := by
  rw [{b.name}_domain_transport]
  exact domainEquivalent x y z

theorem modelRelation (m : ScalarModel) {intro} (v : Nat) (hv : v < {bound}) :
    {alt_post} ↔ {post} := by
  rw [{b.name}_relation_transport]
  exact relationEquivalent x y z v hv

theorem modelCorrect (m : ScalarModel) {intro} (s : State) (input : {alt_domain}) :
    ∃ v, {machine} ∧ v < {bound} ∧ {alt_post} := by
  rw [{b.name}_domain_transport] at input
  obtain ⟨v, ret, bound, rel⟩ := portableCorrect x y z s input
  refine ⟨v, ret, bound, ?_⟩
  rw [{b.name}_relation_transport]
  exact rel

theorem unaryDomain (r : Recurrences) {intro} :
    ({rec_domain}) ↔ ({source_pre}) := modelDomain r.scalar x y z

theorem unaryRelation (r : Recurrences) {intro} (v : Nat) (hv : v < {bound}) :
    {rec_post} ↔ {post} := modelRelation r.scalar x y z v hv

theorem unaryCorrect (r : Recurrences) {intro} (s : State) (input : {rec_domain}) :
    ∃ v, {machine} ∧ v < {bound} ∧ {rec_post} := modelCorrect r.scalar x y z s input

theorem observedMode {intro} (s : State) (input : inputDomain x y z) :
    ∃ v, {machine} ∧ outcome .{mode} True False (outputRelation x y z v) := by
  obtain ⟨v, hret, _, hrel⟩ := portableCorrect x y z s input
  exact ⟨v, hret, (normalOutcome .{mode} _).mpr hrel⟩
#print axioms modelDomain
#print axioms modelRelation
#print axioms modelCorrect
#print axioms unaryDomain
#print axioms unaryRelation
#print axioms unaryCorrect
#print axioms observedMode
#print axioms domainEquivalent
#print axioms relationEquivalent
#print axioms portableCorrect
end {name}
"""
    return text
