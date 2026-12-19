"""Prove properties of the *host-elaborated* header after choose and callable_of."""

from contracts.core import N, B
from contracts.antt import render, environment

IMPORTS = """from RattleDescriptions.Calls use ThisCall, panic
from RattleDescriptions.Callable {0} use Regions, Stated
from RattleGenerated.Source.Generics {0} use choose, function_of
from RattleGenerated.Source.Functions {0} use callable_of
from RattleGenerated.Source.Types {0} use Context, bool, unsigned
from RattleLanguage.Syntax use u32
from std.List use [], ◌∷◌
from RattleOwnership.Model use Model, left_of, right_of, number_of, number as scalar, pair, nil
from RattleOwnership.Formula.Forms {0} use Never, Trivial
"""


def decode(t, x):
    return f"(number_of {x})" if t == N else f"(eqb (number_of {x}) 1)"


def word(t, x):
    return x if t == N else f"(eqb {x} 1)"


def proofs(b):
    c = b.contract
    n = b.name
    intro = "(ctx : Context) (regions : Regions) (call : ThisCall) (args : Model)"
    claim = f"({n}_stated ctx regions)"
    ty = lambda t: "unsigned u32" if t == N else "bool"
    params = ", ".join(map(ty, c.inputs))
    s = f"""
pub {n}_signature : (ctx : Context) →
    ((function_of (choose ctx item_{n} tt)).signature.parameters ≡ [ {params} ]) ×
    ((function_of (choose ctx item_{n} tt)).signature.result ≡ {ty(c.result)})
{n}_signature ctx = (refl, refl)

abbrev pub {n}_stated : Context → Regions → Stated
{n}_stated ctx regions = (callable_of ctx (function_of (choose ctx item_{n} tt)) 0).stated (regions, tt)
"""
    args = []
    spine = "args"
    for sort in c.inputs:
        args.append((decode(sort, "(left_of " + spine + ")"), sort))
        spine = "(right_of " + spine + ")"
    for side, field, output in [
        ("domain", "Requires", False),
        ("relation", "Ensures", True),
    ]:
        label = n + "_" + side
        slots = [(decode(c.result, "ret"), c.result) if output else ("", None), *args]
        ns = environment(slots, N)
        bs = environment(slots, B)
        extra = " (ret : Model)" if output else ""
        arg = " ret" if output else ""
        variables = " ".join(x for x, t in slots if t)
        if output or b.raw("requires"):
            fwd = "λ p. h.0 p.lower"
            back = "λ q. record { lower = h.1 q }"
        else:
            fwd = "λ _. h.0 refl"
            back = "λ _. tt"
        s += f"""
pub {label}_elaborated : {intro}{extra} →
    {claim}.{field} call args{arg} ↔
    So (uAccept (decodeEnv {ns}) {bs} {label}_tree)
{label}_elaborated ctx regions call args{arg} =
  let h = {label}_unary {variables} in
  ({fwd}, {back})
"""
        # Also specialize the arbitrary-model result to the flat RV32 argument vector.
        abi = list("xyz"[: len(c.inputs)])
        packed = "nil"
        for v in reversed(abi):
            packed = f"(pair (scalar {v}) {packed})"
        vals = [(word(t, v), t) for v, t in zip(abi, c.inputs)]
        vals.insert(0, (word(c.result, "v"), c.result) if output else ("", None))
        numbers = environment(vals, N)
        flags = environment(vals, B)
        ret = " (scalar v)" if output else ""
        binders = " ".join(abi + (["v"] if output else []))
        s += f"""
pub {label}_packed : (ctx : Context) (regions : Regions) (call : ThisCall) ({binders} : ℕ) →
    {claim}.{field} call {packed}{ret} ↔
    So (uAccept (decodeEnv {numbers}) {flags} {label}_tree)
{label}_packed ctx regions call {binders} =
  {label}_elaborated ctx regions call {packed}{ret}
"""
    total = "Trivial" if c.mode == "total" else "Never"
    panic = "Trivial" if c.mode == "partial" else "Never"
    s += f"""
pub {n}_effects : {intro} →
    ({claim}.IsTotal call args ≡ {total}) ×
    ({claim}.Allows call args panic ≡ {panic})
{n}_effects ctx regions call args = (refl, refl)
"""
    return s


def elaborate(items):
    aliases = ", ".join(b.name + " as item_" + b.name for b, m in items)
    return (
        f"from Bindings {{0}} use {aliases}\n"
        + IMPORTS
        + render([b for b, m in items])
        + "\n".join(proofs(b) for b, m in items)
    )
