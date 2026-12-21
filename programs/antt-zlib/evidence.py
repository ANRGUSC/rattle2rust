"""Extract linked checked MIR and a navigable slice of the compiler's AnTT caches."""

import hashlib
import json
import re
import shutil
import struct
import subprocess


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha256(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def verdict_args(actions):
    """Require the actual program verdict. A plain 'mir ROOT' is a different compiler step."""
    [args] = [list(action["arguments"]) for action in actions if action["mnemonic"] == "RattleVerdict"]
    require(args[1] == "verdict", "wrong Rattle step")
    for bad in ("--unproved", "--axiom", "--image", "--trial", "--mir", "--only", "--no-callees"):
        require(not any(x.split("=", 1)[0] == bad for x in args), f"unexpected option {bad}")
    for flag in ("--crate-name", "--output", "--checked-logic", "--whole-program", "-O3", "--no-fallback"):
        require(args.count(flag) == 1, f"missing or repeated {flag}")
    require(args[args.index("--crate-name") + 1] == "round_trip", "wrong crate")
    require(args[args.index("--output") + 1].endswith("/examples/zlib/round_trip/round_trip.verdict"),
            "wrong verdict output")
    for path in ("examples/zlib/format/format.typing", "examples/zlib/zip/zip.typing",
                 "examples/zlib/variants/lean_zip/codec.typing", "examples/zlib/round_trip/round_trip.theorem"):
        require(sum(x.endswith("/" + path) for x in args) == 1, "missing or repeated " + path)
    return args


def export_mir(root, bin_dir, bazel, options, target, out):
    query = [*bazel, "aquery", *options, "--output=jsonproto", f'mnemonic("RattleVerdict", {target})']
    graph = json.loads(subprocess.check_output(query, cwd=root))
    args = verdict_args(graph["actions"])
    execution_root = bin_dir.parents[2]
    generated = execution_root / args[args.index("--output") + 1]
    require(generated.samefile(bin_dir / "examples/zlib/round_trip/round_trip.verdict"), "stale action")
    (out / "verdict.json").write_text(json.dumps(args, indent=2) + "\n")
    args[0] = root / "build/rattle"
    mir = execution_root / "round_trip.mir"
    args[args.index("--output") + 1] = mir
    subprocess.run([*args, "--mir"], cwd=execution_root, check=True)
    require(mir.stat().st_size > 12, "truncated MIR")
    with mir.open("rb") as f:
        depth, main = struct.unpack("<IQ", f.read(12))
    require(depth == 128, "unexpected max_type_depth")
    shutil.copyfile(mir, out / mir.name)
    return {"max_type_depth": depth, "main_id": main, "sha256": sha256(out / mir.name),
            "verdict_args_sha256": sha256(out / "verdict.json")}


def metadata(path):
    """Read format-98 headers for indexing only. AnTT is responsible for proof checking."""
    fields, imports = {}, []
    with path.open("rb") as src:
        while "body" not in fields:
            line = src.readline()
            require(line.startswith(b"--@ ") and line.endswith(b"\n"), f"invalid header {path}")
            key, _, value = line[4:-1].partition(b" ")
            if key == b"import":
                imports.append(value.split(b" ", 1)[0].decode())
            elif key in (b"antt-checked", b"module", b"holes", b"items", b"body", b"skipped", b"refused"):
                name = key.decode()
                require(name not in fields, f"duplicate {name}")
                fields[name] = value.decode()
        require(src.tell() + int(fields["body"]) == path.stat().st_size, "bad body size")
    require(fields["antt-checked"] == "98", "wrong AnTT format")
    require(fields["holes"] == "[]" and not {"skipped", "refused"}.intersection(fields), "unfinished proof")
    return {"module": fields["module"], "items": int(fields["items"]),
            "imports": sorted(imports), "sha256": sha256(path)}


FAMILIES = (
    "Rattle-format-types", "Rattle-format-specs.Tables",
    "Rattle-round_trip-contracts", "Rattle-round_trip-crate-src",
    "Rattle-round_trip-crate-given", "Rattle-round_trip-crate-needs",
    "Rattle-round_trip-crate-proofs.Guarantee", "Program",
)


def export_objects(bin_dir, out):
    zlib = bin_dir / "examples/zlib"
    records = {}
    for step in ("format/format.contracts", "round_trip/round_trip.theorem", "round_trip/round_trip.verdict"):
        cache = zlib / (step + ".cache")
        for file in sorted(cache.rglob("*.oantt")):
            if not file.name.startswith(("Rattle-format-", "Rattle-round_trip-", "Program")):
                continue
            key = file.relative_to(zlib)
            target = out / "proofs" / key
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(file, target)
            records[str(key)] = metadata(target)
    for prefix in FAMILIES:
        require(any(item["module"].startswith(prefix) and item["items"] > 0 for item in records.values()),
                "missing checked module " + prefix)
    return records


def source_index(root):
    """Index the exact hand-authored sources. Offsets are UTF-8 byte offsets, end exclusive."""
    zlib = root / "examples/zlib"
    files = {}
    for folder in ("format", "round_trip", "zip"):
        for file in sorted((zlib / folder).rglob("*")):
            if file.suffix not in (".rt", ".antt"):
                continue
            files[str(file.relative_to(root))] = sha256(file)
    main = (zlib / "round_trip/src/main.rt").read_bytes()
    spans = {}
    for m in re.finditer(rb"^fn (\w+)\(.*?^\}", main, re.M | re.S):
        spans[m[1].decode()] = {"start": m.start(), "end": m.end(), "source": m[0].decode()}
    require(list(spans) == ["round_trip", "comes_back", "main"], "unexpected application functions")
    tables = {}
    source = (zlib / "format/src/tables.rt").read_text()
    for name, size, body in re.findall(r"pub static (\w+): \[usize; (\d+)\] = \[([^\]]+)\];", source):
        tables[name] = [int(word) for word in body.split(",") if word.strip()]
        require(len(tables[name]) == int(size), "bad table length")
    require(len(tables) == 5, "missing RFC 1951 table")
    return {"sources": files, "application_functions": spans, "format_tables": tables}
