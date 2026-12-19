"""Regenerate the pinned AnTT and Lean correspondence study."""

import hashlib, json, os, re, subprocess, time, tempfile, argparse
from pathlib import Path
from frontends.rattle.suite import ROOT, PIN, REPO, suite, digest, prelude
from frontends.rattle import extraction, compiler, projections
from frontends.rattle.contracts import require
from contracts.lean import LANGUAGE
from contracts.antt import render
from contracts.core.equations import common_equations, unary_equations, recurrence_laws
from r2r.build import code
from backends.rv2lean.contracts import attach
from r2r.proof import audit, RV


def chunks(items):
    index = json.loads((ROOT / "evidence/index.json").read_text())
    for b, m in items:
        for arch in ("rv32im", "rv32imc"):
            key = b.name + "_" + arch
            cert = (ROOT / "evidence" / index[key]["module"]).read_text()
            tag = "Cert_" + key
            require(
                index[key]["level"] == "application"
                and ("namespace " + tag + "\n") in cert,
                "wrong certificate",
            )
            elf = (ROOT / "evidence/elf" / (key + ".elf")).read_bytes()
            require(hashlib.sha256(elf).hexdigest() in cert, "ELF digest")
            addr, raw = code(ROOT / "evidence/elf" / (key + ".elf"))
            image = (
                cert.split("namespace " + tag + "\n", 1)[1]
                .split("def image :", 1)[1]
                .split("def blocks", 1)[0]
            )
            for field in ("base", "entry"):
                require(
                    int(re.search(field + r" := (0x[\da-fA-F]+)", image)[1], 16)
                    == addr,
                    "address " + key,
                )
            literals = bytes(
                int(v, 16)
                for v in re.findall(
                    r"0x([a-fA-F0-9]+)", image.split("text := [", 1)[1].split("]", 1)[0]
                )
            )
            require(literals == raw, "image bytes " + key)
            yield b, arch, tag, cert


def lean_text(group, overrides=None):
    starts = [
        "import RV2Lean.Rules",
        LANGUAGE.read_text(),
        LANGUAGE.with_name("Primitives.lean").read_text(),
    ]
    goals = [
        "Portable.reflects",
        "Portable.Recurrences.scalar",
        "Portable.Recurrences.canonical",
        "Portable.Recurrences.agrees",
        "Portable.ScalarModel.standard",
        "Portable.ScalarModel.transport",
        "Portable.normalOutcome",
        "Portable.flagDomain",
        "Portable.flagRoundTrip",
    ]
    for b, arch, name, cert in group:
        wrap = "Archive_" + name
        source = cert.replace("import RV2Lean.Rules\n", "")
        bridge = attach(b, name, cert, (overrides or {}).get(b.name))
        starts.extend([f"namespace {wrap}", source, bridge, f"end {wrap}"])
        goals.extend(
            wrap + "." + name + "." + g
            for g in (
                "correspondence",
                "scalar_correct",
                "application",
                "satisfies",
                b.name + "_domain_reflects",
                b.name + "_relation_reflects",
                b.name + "_domain_transport",
                b.name + "_relation_transport",
                "modelDomain",
                "modelRelation",
                "modelCorrect",
                "unaryDomain",
                "unaryRelation",
                "unaryCorrect",
                "observedMode",
                "domainEquivalent",
                "relationEquivalent",
                "portableCorrect",
            )
        )
    return "\n".join(starts), goals


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")


def emit(out, items):
    out.mkdir(exist_ok=True, parents=True)
    src = out / "src"
    src.mkdir(exist_ok=True)
    antt = render([b for b, m in items])
    (src / "Lib.antt").write_text(antt)
    (out / "Extraction.antt").write_text(extraction.render(items))
    (out / "headers.tsv").write_text(compiler.rows(items))
    (out / "Elaborated.antt").write_text(projections.elaborate(items))
    manifest = []
    for b, m in items:
        manifest.append(
            dict(
                name=b.name,
                arguments=b.args,
                origin=m,
                clauses=b.clauses,
                contract=b.contract.record(),
            )
        )
    write_json(
        out / "contracts.json",
        dict(
            format=1,
            rattle=PIN,
            prelude=prelude(),
            equations=common_equations(antt, LANGUAGE.read_text()),
            unary_equations=unary_equations(antt, LANGUAGE.read_text()),
            recurrence_laws=recurrence_laws(
                antt, LANGUAGE.with_name("Primitives.lean").read_text()
            ),
            contracts=manifest,
        ),
    )
    jobs = []
    group = list(chunks(items))
    for target in ("rv32im", "rv32imc"):
        text, goals = lean_text([x for x in group if x[1] == target])
        for b, m in items:
            for side, expr in [
                ("domain", b.contract.pre),
                ("relation", b.contract.post),
            ]:
                label = b.name + "_" + side + "_tree"
                require(
                    antt.count(label + " = " + expr.text() + "\n") == 1
                    and text.count(label + " : Formula := " + expr.text() + "\n") == 1,
                    "different portable terms " + label,
                )
        file = out / (target + ".lean")
        file.write_text(text)
        jobs.append((file, goals))
    return jobs


def run_lean(file, goals):
    require(
        not re.search(
            r"\b(sorry|admit|axiom|native_decide|sorryAx)\b", file.read_text()
        ),
        "placeholder or unchecked proof",
    )
    result = subprocess.run(
        ["lake", "env", "lean", "-M1600", "-j2", file.resolve()],
        cwd=RV,
        capture_output=True,
        text=True,
        timeout=300,
    )
    log = result.stdout + result.stderr
    if result.returncode or "sorryAx" in log:
        file.with_suffix(".failure").write_text(log)
        raise ValueError("Lean failed, see " + str(file.with_suffix(".failure")))
    audit(log, goals)
    # Exclude paths and linter advice from the archived list of kernel dependencies.
    lines = re.findall(
        r"'[^'\n]+' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)",
        log,
    )
    summary = "\n".join(" ".join(x.split()) for x in lines) + "\n"
    audit(summary, goals)
    file.with_suffix(".audit").write_text(summary)
    return len(goals)


def lean(out, jobs):
    from r2r.proof import prepare

    prepare()
    checks = {}
    for file, goals in jobs:
        t = time.monotonic()
        count = run_lean(file, goals)
        checks[file.stem] = dict(
            audited=count,
            checked_functions=14,
            seconds=round(time.monotonic() - t, 3),
            sha256=digest(file.read_text()),
        )
        print(file.name, checks[file.stem], flush=True)
    write_json(out / "lean.json", checks)


def command(args, cwd, env=None):
    return subprocess.run(
        args, cwd=cwd, env=env, capture_output=True, text=True, timeout=300
    )


def antt(out, items):
    lib = REPO / "antt/lib"
    require(
        not subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=normal"],
            cwd=REPO,
        ),
        "AnTT working tree differs from pin",
    )
    names = ["ContractStudy.reflects"] + [
        "ContractStudy." + b.name + "_" + side
        for b, m in items
        for side in ("domain", "relation")
    ]
    names += [
        "ContractStudy." + key
        for key in (
            "plus_ok minus_ok times_ok divide_ok rem_ok eq_ok lt_ok le_ok faithful neg_ok "
            "same_ok both_ok chooseN_ok chooseB_ok addition subtraction multiplication zero_divisor "
            "euclidean comparisons number_transport flag_transport native_transport native_complete"
        ).split()
    ]
    names += [
        "ContractStudy." + b.name + "_" + side + "_unary"
        for b, _ in items
        for side in ("domain", "relation")
    ]
    cfg = dict(
        name="ContractStudy",
        mounts={"std": str(lib), "native": str(lib / "native")},
        **{"native-extensions": ["nat"]},
    )
    check_project(out, items, "antt", out / "src/Lib.antt", names, cfg)
    ref = REPO / "rattle/reference"
    cfg = json.loads((ref / "antt-project.json").read_text())
    cfg["mounts"] = {k: str((ref / v).resolve()) for k, v in cfg["mounts"].items()}
    cfg["name"] = "RattleCheck"
    names = ["RattleCheck." + b.name + "_extracted" for b, _ in items]
    check_project(out, items, "extraction", out / "Extraction.antt", names, cfg)


def check_project(out, items, key, path, names, cfg):
    t = time.monotonic()
    bin_dir = REPO / "antt/target/release"
    steps = ["--step-limit", "100000000"]
    exts = cfg["native-extensions"]
    with tempfile.TemporaryDirectory(dir=out) as work:
        root = Path(work).resolve()
        write_json(root / "antt-project.json", cfg)
        (root / "src").mkdir()
        src = root / "src/Lib.antt"
        src.write_bytes(path.read_bytes())
        env = dict(os.environ, ANTT_CACHE_DIR=str(root / "cache"))

        def run(args):
            result = command([bin_dir / args[0], *args[1:]], root, env)
            log = result.stdout + result.stderr
            if result.returncode:
                (out / (key + ".failure")).write_text(log)
                raise ValueError("AnTT check failed: " + log[:1000])
            return log

        log = run(["antt", "check", *steps, "--no-cache", "src"])
        require("0 rejected, 0 with holes" in log, log)
        # Checking a directory in a fresh cache exports all checked modules for replay.
        run(["antt", "check", *steps, "src"])
        show = [arg for name in names for arg in ("--show", name)]
        replay = run(
            [
                "antt-core",
                "--kernel",
                "both",
                "--allow-native-ext",
                ",".join(exts),
                *steps,
                "--hashes",
                *show,
                "cache",
            ]
        )
        require(
            all("kernel: " + kernel in replay for kernel in ["new", "proved"])
            and "passed" in replay,
            replay[-500:],
        )
        for name in names:
            require(
                'of the statement of "' + name + '":' in replay,
                "missing statement " + name,
            )
        require(replay.count("axioms: none") == len(names), "axiom audit")
        (out / (key + ".audit")).write_text(replay)
    data = dict(
        functions=len(items),
        statements=names,
        kernels=["new", "proved"],
        native=exts,
        axioms=[],
        sha256=digest(path.read_text()),
        seconds=round(time.monotonic() - t, 3),
    )
    write_json(out / (key + ".json"), data)
    print("AnTT checked", len(names), "statements with both kernels", flush=True)


MUTATIONS = [
    ("checks", "domain", "(nLit 1000)", "(nLit 999)"),
    ("is_at_most", "relation", "(pLe (nRef 1) (nRef 2))", "(pLe (nRef 2) (nRef 1))"),
    ("alike", "relation", "(bNeg (bRef 2))", "(bRef 2)"),
]


def mutate(text):
    lines = text.splitlines(keepends=True)
    for name, side, old, new in MUTATIONS:
        label = name + "_" + side + "_tree"
        matches = [
            i
            for i, line in enumerate(lines)
            if line.startswith((label + " = ", "def " + label + " : Formula := "))
        ]
        require(
            len(matches) == 1 and lines[matches[0]].count(old) == 1,
            "missing mutation target " + label,
        )
        i = matches[0]
        lines[i] = lines[i].replace(old, new)
    return "".join(lines)


def controls(out, items):
    with tempfile.TemporaryDirectory(dir=out) as work:
        root = Path(work).resolve()
        lib = REPO / "antt/lib"
        write_json(
            root / "antt-project.json",
            dict(
                name="ContractStudy",
                mounts={"std": str(lib), "native": str(lib / "native")},
                **{"native-extensions": ["nat"]},
            ),
        )
        (root / "src").mkdir()
        (root / "src/Lib.antt").write_text(mutate((out / "src/Lib.antt").read_text()))
        bad = command(
            [REPO / "antt/target/release/antt", "check", "--no-cache", "src"], root
        )
        a = bad.stdout + bad.stderr
        require(bad.returncode == 1, a[-500:])
        module = root / "Mutant.lean"
        text, _ = lean_text(
            [
                row
                for row in chunks(items)
                if row[1] == "rv32im" and row[0].name in {m[0] for m in MUTATIONS}
            ]
        )
        module.write_text(mutate(text))
        bad = command(["lake", "env", "lean", "-M1600", "-j2", module], RV)
        l = bad.stdout + bad.stderr
        require(bad.returncode == 1, l[-500:])
        records = []
        for name, side, old, new in MUTATIONS:
            goal = name + "_" + side
            require("TypeMismatch: in `" + goal + "`" in a, a[:1600])
            lean_goal = "Cert_" + name + "_rv32im." + side + "Equivalent"
            require(
                lean_goal + "' depends on axioms: [sorryAx" in l
                or re.search(
                    re.escape(lean_goal) + r"' depends on axioms: \[[^\]]*sorryAx", l
                ),
                l[:1600],
            )
            records.append(
                dict(
                    name=name,
                    side=side,
                    before=old,
                    after=new,
                    antt_rejected=goal,
                    lean_rejected=lean_goal,
                )
            )
        write_json(out / "controls.json", records)
        print("Both checkers rejected all", len(records), "mutants")


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, default=ROOT / "build/contract-study")
    parser.add_argument(
        "--stage", choices=["emit", "lean", "antt", "elaborate", "all"], default="all"
    )
    args = parser.parse_args(argv)
    items = suite()
    jobs = emit(args.out, items)
    if args.stage in ("lean", "all"):
        lean(args.out, jobs)
    if args.stage in ("antt", "all"):
        antt(args.out, items)
    if args.stage in ("elaborate", "all"):
        require(
            not subprocess.check_output(["git", "status", "--porcelain"], cwd=REPO),
            "Rattle source drift",
        )
        write_json(args.out / "elaboration.json", compiler.replay(args.out, items))
    if args.stage == "all":
        controls(args.out, items)
