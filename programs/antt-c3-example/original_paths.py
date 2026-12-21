"""A second view of the same export, with original path definitions enabled."""

CORE = {
    "core:prop-valued-path-motive", "core:path-with-constant-family",
    "core:dimension-independent-path-abstraction", "core:path-reversal",
    "core:path-composition", "core:pointwise-path-congruence",
}
PATHS = ["std.Path." + n for n in ("◌≡◌", "refl", "sym", "◌∙◌", "ap")]
SEALS = {
    "std.Nat.@{mul-add}": "std.Nat.mul-add",
    "std.Nat.@{add-mul}": "std.Nat.add-mul",
}
SEAL_DIGESTS = [
    "d3e78e1108bd4ffd5966c1559314857434a41aab001d52f0c38ddc935136594b",
    "2186497a570347aec47b00165cfc89e4a0c1524eba33de61d4a75c93bf51b911",
]


def check_family(row):
    beta = row.get("iota_rules", [])
    if (row.get("eliminator_status") != "definition" or
            row.get("eliminator_axioms") != [] or len(beta) != 2 or
            any(b["status"] != "proof_term" or b.get("axioms") != [] for b in beta)):
        raise ValueError(f"missing natural eliminator or computation rule: {row}")


def original_paths(e, names, lean):
    from antt2lean.cli import dependency_order, original_failures
    from antt2lean.translate import translate

    closure = dependency_order(e, ["std.Nat.add-mul"])
    expected = set(names + PATHS) | set(SEALS) | {n + ".@unfolding" for n in SEALS.values()}
    if (set(closure) != expected or len(closure) != len(expected)
            or any(e.items[n].admission != 1 or e.assumptions[n] for n in closure)):
        raise ValueError("unexpected arithmetic closure")
    for key, name in SEALS.items():
        token, law = e.items[key], e.items[name]
        if (token.form != "antt symbol iface" or token.arity or token.mentions
                or token.digests() != SEAL_DIGESTS or law.form != "antt sealed iface"
                or key not in law.mentions or name + ".@unfolding" not in law.mentions):
            raise ValueError(f"invalid sealing metadata for {name}")

    # No name mappings, including std.Path. The two noncomputational sealing
    # tokens must remain visible as refusals. They never become Lean axioms.
    src, rows = translate(e, closure, lean=lean, reprove=False, original_names=closure)
    ledger = set()
    for name, row in zip(closure, rows, strict=True):
        if name != row["name"] or row["digests"] != e.items[name].digests():
            raise ValueError("unexpected translation order")
        if name in SEALS:
            if row["status"] != "unsupported" or row["reason"] != "not an ordinary definition":
                raise ValueError(f"unexpected symbol treatment: {row}")
            continue
        expected_kind = "inductive" if name == names[0] else "definition"
        if row["status"] != expected_kind or row.get("axioms") != []:
            raise ValueError(f"declaration did not replay axiom-free: {row}")
        if name == names[0]:
            check_family(row)
        if name in SEALS.values() and row.get("unfolding") != e.items[name + ".@unfolding"].digests():
            raise ValueError(f"unfolding mismatch for {name}")
        ledger.update(row.get("set_level_interpretations", []))
    if ledger != CORE:
        raise ValueError(f"unexpected core interpretation ledger: {ledger}")
    failures = original_failures(rows)
    refused = set(SEALS) | {row["name"] for row in rows if row.get("set_level_interpretations")}
    if len(refused) != 16 or set(failures) != refused:
        raise ValueError(f"unexpected strict closure result: {failures}")
    return src, rows, failures
