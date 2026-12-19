"""Replay the compiler's scalar clause builders in its own AnTT host."""

import re, json, subprocess
from pathlib import Path
from .suite import REPO, blob, digest
from .contracts import require


def driver():
    base = "compiler/proving/descriptions/src/"
    code = Path(__file__).with_name("driver.rs").read_text()
    for marker, file, names in [
        (
            "methods",
            "clauses",
            "has all_of raised triple by_marks of_ghosts of_arguments",
        ),
        ("helpers", "terms", "list lambdas call"),
        (
            "marks",
            "clauses/beside",
            "of_words read_spec spec_of_marks at_any_arguments",
        ),
    ]:
        source = blob(base + file + ".rt")
        parts = []
        if marker == "marks":
            parts.append(re.search(r"const WORDS: .*?\n\];", source, re.S)[0])
        for name in names.split():
            match = re.search(
                r"^( *)((?:pub )?fn " + name + r"\(.*?\n\1\})", source, re.M | re.S
            )
            require(match, "missing builder " + name)
            parts.append(match[0])
        code = code.replace("// @" + marker, "\n".join(parts))
    return code


def folders():
    dirs = {}

    def visit(folder):
        folder = folder.resolve()
        cfg = json.loads((folder / "antt-project.json").read_text())
        if cfg["name"] in dirs:
            return
        for sub in cfg.get("mounts", {}).values():
            visit(folder / sub)
        dirs[cfg["name"]] = folder / cfg.get("src", "src")

    visit(REPO / "rattle/logic/generated")
    return "".join(f"{k}\t{v}\n" for k, v in dirs.items())


def rows(items):
    lines = []
    for b, _ in items:
        c = b.contract
        pre, post = b.raw("requires"), b.raw("ensures")
        require(len(pre) <= 1 and len(post) == 1, "unexpected clauses")
        cols = [
            b.name,
            c.mode,
            ",".join(b.args),
            ",".join(s.value for s in c.inputs),
            c.result.value,
            *(pre or [""]),
            post[0],
        ]
        require(all(not re.search(r"[\t\n\r]", x) for x in cols), "multiline term")
        lines.append("\t".join(cols))
    return "\n".join(lines) + "\n"


def compile_host(work):
    """Link the host against the exact AnTT libraries built by setup.sh."""
    antt = REPO / "antt"
    release = antt / "target/release"
    paths = list(release.glob("build/*/*/out"))
    paths.append(release / "deps")
    paths = [p for p in paths if p.is_dir()]
    deps = [arg for p in paths for arg in ("-L", "dependency=" + str(p))]
    extern = []
    for name in (
        "antt_elab",
        "antt_meter",
        "antt_native",
        "antt_process_sys",
        "antt_terms",
        "antt_text",
    ):
        candidates = [f for d in paths for f in d.glob("lib" + name + "-*.rlib")]
        require(candidates, "missing " + name + " (run scripts/setup.sh --with-rattle)")
        # Cargo can retain earlier builds. rustc checks dependency compatibility.
        lib = max(candidates, key=lambda p: p.stat().st_mtime_ns)
        extern += ["--extern", name + "=" + str(lib)]
    facade = work / "libantt_facade.rlib"
    common = ["rustc", "--edition", "2024", "-Funsafe-code", *deps]
    subprocess.run(
        [
            *common,
            "--crate-name",
            "antt_facade",
            "--crate-type",
            "rlib",
            REPO / "rattle/compiler/antt-facade/src/lib.rs",
            "-o",
            facade,
            *extern,
        ],
        cwd=antt,
        check=True,
        timeout=300,
    )
    (work / "driver.rs").write_text(driver())
    subprocess.run(
        [
            *common,
            work / "driver.rs",
            "--extern",
            "antt_facade=" + str(facade),
            "-o",
            work / "driver",
        ],
        cwd=antt,
        check=True,
        timeout=300,
    )


def obligations(items):
    for b, m in items:
        for suffix in (
            "signature",
            "domain_elaborated",
            "relation_elaborated",
            "domain_packed",
            "relation_packed",
            "effects",
        ):
            yield f"Results.{b.name}_{suffix}"


def host_controls(work, table):
    # Change one compiler input at a time while keeping the portable formulas fixed.
    controls = [
        ("checks", "x < 1000", "x < 999", ["1000", "999"]),
        ("is_at_most", "a,b", "b,a", ["left_of args", "right_of args", "≤"]),
        ("alike", "total", "partial", ["IsTotal", "Trivial"]),
        (
            "lower_row",
            "nat,bool",
            "nat,nat",
            ["signature.parameters", "bool", "unsigned u32"],
        ),
    ]
    evidence = []
    for name, old, new, marks in controls:
        (row,) = [s for s in table.splitlines() if s.startswith(name + "\t")]
        require(row.count(old) == 1, "wrong control input")
        (work / "headers.tsv").write_text(table.replace(row, row.replace(old, new)))
        result = subprocess.run(
            [work / "driver", "cache"],
            cwd=work,
            capture_output=True,
            text=True,
            timeout=300,
        )
        require(
            result.returncode == 1
            and "in `Results`" in result.stderr
            and all(m in result.stderr for m in marks),
            "missing expected rejection " + name + ": " + result.stderr[:600],
        )
        evidence.append(
            dict(
                name=name,
                before=old,
                after=new,
                diagnostic=result.stderr.splitlines()[0],
            )
        )
    (work / "headers.tsv").write_text(table)
    return evidence


def replay(out, items, *, controls_for=host_controls):
    import tempfile, time

    t = time.monotonic()
    table = (out / "headers.tsv").read_text()
    proof = (out / "Elaborated.antt").read_text()
    names = list(obligations(items))
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        work = Path(tmp).resolve()
        compile_host(work)
        (work / "folders.tsv").write_text(folders())
        (work / "headers.tsv").write_text(table)
        (work / "Elaborated.antt").write_text(proof)
        result = subprocess.run(
            [work / "driver", "cache"],
            cwd=work,
            capture_output=True,
            text=True,
            timeout=900,
        )
        require(
            result.returncode == 0 and f"Accepted {len(items)} headers" in result.stdout,
            result.stderr[:1200],
        )
        print(result.stdout.strip(), flush=True)
        result = subprocess.run(
            [
                REPO / "antt/target/release/antt-core",
                "--kernel",
                "both",
                "--allow-native-ext",
                "nat,char,string",
                "--hashes",
                *(v for n in names for v in ["--show", n]),
                "cache",
            ],
            cwd=work,
            capture_output=True,
            text=True,
            timeout=900,
        )
        log = result.stdout + result.stderr
        require(
            result.returncode == 0
            and "kernel: new" in log
            and "kernel: proved" in log
            and log.strip().endswith("passed"),
            log[-700:],
        )
        require(
            log.count("axioms: none") == len(names)
            and all('of the statement of "' + n + '":' in log for n in names),
            "missing projection or axiom audit",
        )
        # Each --show lists the full dependency closure. Keep statement and body
        # hashes and a digest of the full transcript instead of repeated imports.
        summary = [
            s
            for s in log.splitlines()
            if not s.startswith("-- content hash")
            or '"Bindings.' in s
            or "of the statement of" in s
        ]
        (out / "elaboration.audit").write_text("\n".join(summary) + "\n")
        print(
            "Both kernels checked",
            len(names),
            "elaborated contract projections",
            flush=True,
        )
        controls = controls_for(work, table)
        print("Elaboration rejected", len(controls), "changed headers", flush=True)
    return dict(
        functions=len(items),
        statements=names,
        kernels=["new", "proved"],
        native=["nat", "char", "string"],
        axioms=[],
        sha256=digest(proof),
        headers_sha256=digest(table),
        driver_sha256=digest(driver()),
        transcript_sha256=digest(log),
        controls=controls,
        seconds=round(time.monotonic() - t, 3),
    )
