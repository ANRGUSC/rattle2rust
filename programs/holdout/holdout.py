"""Offline custodian tool for a new 20-sketch holdout. No checkout or execution of candidates."""
import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import hmac
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASELINES = {
    "espbench/programs.json": "60e4b2df44407c3c43cdd9a68649512463edc97e6d1d42b4a738646f8b3affb2",
    "programs/frozen.json": "e4fc79129e3f0390a569f4313e9434e30729733c3c89f01f75f6dc3be8a4ba76",
}
COUNT = 20
OUTCOMES = ("pass", "fail", "unsupported", "timeout", "error", "contaminated", "withdrawn")


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def decode(raw):
    def unique(pairs):
        require(len(pairs) == len(dict(pairs)), "duplicate JSON key")
        return dict(pairs)
    return json.loads(raw, object_pairs_hook=unique)


def read(path, receipt=None):
    raw = path.read_bytes()
    if receipt is not None:
        require(sha(raw) == receipt, "receipt mismatch")
    return decode(raw)


def save(path, value):
    raw = encode(value)
    with os.fdopen(
            os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "wb") as out:
        out.write(raw)
        out.flush()
        os.fsync(out.fileno())
    return sha(raw)


def git(repo, *args):
    # A partial clone must fail closed, never fetch a missing object.
    env = {**os.environ, "GIT_NO_LAZY_FETCH": "1", "GIT_ALLOW_PROTOCOL": ""}
    return subprocess.check_output(["git", "--no-replace-objects", "-C", repo, *args], env=env,
                                   stderr=subprocess.DEVNULL)


def key(s):
    k = re.sub("[^a-z0-9]", "", s.casefold())
    require(k, "empty normalized name")
    return k


def families(s):
    parts = s.replace("\\", "/").split("/")
    return {key(s), key(parts[-1])}


def index(rows):
    seen = {k: set() for k in ("name", "path", "blob", "sha256", "family", "origin")}
    for r in rows:
        seen["name"].add(key(PurePosixPath(r["path"]).stem))
        seen["path"].add(r["path"].casefold())
        seen["blob"].add(r["blob"])
        if "sha256" in r:
            seen["sha256"].add(r["sha256"])
        seen["family"].update(families(r["family"]))
        parts = r["path"].casefold().split("/")
        if len(parts) >= 4 and parts[0] == "libraries" and parts[2] == "examples":
            seen["family"].add(key(parts[3] if parts[1] == "esp32" else parts[1]))
        seen["origin"].update([r["repo"].casefold(), r.get("origin", r["repo"]).casefold()])
    return seen


def collisions(row, seen):
    return sorted(k for k,v in index([row]).items() if seen[k] & v)


def baselines():
    result = {}
    for path, digest in BASELINES.items():
        doc = read(ROOT/path, digest)
        rows = doc["programs"]
        require(len(rows) == len({x["blob"] for x in rows}) == 100, "invalid frozen cohort")
        result[path] = index([{**row, "repo": doc["repo"]} for row in rows])
    return result


def pipeline():
    commit = git(ROOT, "rev-parse", "--verify", "HEAD").decode().strip()
    require(not git(ROOT, "status", "--porcelain"), "dirty pipeline")
    for path in ("holdout.py", "PROTOCOL.md", *BASELINES):
        rel = path if "/" in path else "programs/holdout/" + path
        require(git(ROOT, "show", f"HEAD:{rel}") == (ROOT/rel).read_bytes(), "untracked pipeline input")
    return {"commit": commit, "sampler": sha(Path(__file__).read_bytes()),
            "protocol": sha((HERE/"PROTOCOL.md").read_bytes()), "baselines": BASELINES}


def now():
    return datetime.now(timezone.utc).isoformat()


def hexid(value, n):
    return isinstance(value, str) and re.fullmatch(f"[0-9a-f]{{{n}}}", value)


def register(work, plan, environment):
    baselines()
    fields = {"curator", "reviewer", "frame_rule", "criterion", "command", "environment_sha256",
              "timeout_s", "seed_sha256", "prior_exposure_check"}
    require(set(plan) == fields, "registration fields")
    require(all(isinstance(plan[k], str) and plan[k].strip() for k in fields-{"timeout_s"}),
            "missing protocol detail")
    require(hexid(plan["seed_sha256"],64) and hexid(plan["environment_sha256"],64)
            and type(plan["timeout_s"]) is int and plan["timeout_s"] > 0
            and key(plan["curator"]) != key(plan["reviewer"]), "invalid registration")
    env = environment.read_bytes()
    require(env.strip() and sha(env) == plan["environment_sha256"], "environment lock mismatch")
    locked = pipeline()
    work.mkdir(mode=0o700)
    return save(work/"registration.json", dict(version=1, size=COUNT, registered=now(),
                                               pipeline=locked, plan=plan))


def verify_source(root, row):
    repo = (root/row["repo"]).resolve()
    require(repo.is_relative_to(root.resolve()), "source outside snapshot directory")
    rev = row["revision"]
    require(git(repo, "cat-file", "-t", rev) == b"commit\n", "expected a commit")
    entry = git(repo, "ls-tree", "-z", rev, "--", ":(literal)"+row["path"])
    require(entry == f"100644 blob {row['blob']}\t{row['path']}\0".encode(), "source tree mismatch")
    raw = git(repo, "cat-file", "blob", row["blob"])
    blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    require(raw.strip() and blob == row["blob"] and sha(raw) == row["sha256"], "source mismatch")


def valid(row):
    fields = {"repo", "origin", "revision", "path", "family", "blob", "sha256", "license",
              "review_sha256"}
    require(set(row) == fields and all(isinstance(v,str) and v.strip() for v in row.values()),
            "candidate fields")
    for k in ("repo","origin"):
        require(re.fullmatch(r"[a-z0-9][a-z0-9_.-]*/[a-z0-9][a-z0-9_.-]*", row[k]), "repo syntax")
    path = row["path"]
    require(re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_./ -]*\.ino", path)
            and not set(path.split("/")) & {"", ".", ".."}, "unsafe candidate path")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_./ -]*", row["family"]), "family syntax")
    for k in ("revision", "blob", "sha256", "review_sha256"):
        require(hexid(row[k], 40 if k in ("revision","blob") else 64), "invalid identity")


def screen(work, receipt, catalog, snapshots):
    reg = read(work/"registration.json", receipt)
    require(pipeline() == reg["pipeline"], "pipeline changed")
    frozen = baselines()
    # No candidate file or catalog is opened until registration is checked.
    rows = read(catalog)
    require(isinstance(rows,list) and len(rows) >= COUNT, "too few candidates")
    counts, eligible, identities = Counter(), [], set()
    for row in rows:
        valid(row)
        ident = (row["repo"], row["revision"], row["path"])
        require(ident not in identities, "repeated catalog identity")
        identities.add(ident)
        reasons = [name + "/" + reason for name, seen in frozen.items()
                   for reason in collisions(row, seen)]
        if reasons:
            counts.update(reasons)
            continue
        review = read(snapshots/"reviews"/(row["review_sha256"] + ".json"), row["review_sha256"])
        subject = {k:v for k,v in row.items() if k != "review_sha256"}
        require(review.get("subject") == subject and review.get("reviewer") == reg["plan"]["reviewer"]
                and all(review.get(k) is True for k in
                        ("substantive","permitted","unseen","no_known_clones","family_checked")),
                "review incomplete")
        verify_source(snapshots, row)
        eligible.append(row)
    require(len(eligible) >= COUNT, "too few eligible candidates")
    return save(work/"screen.json", dict(registration=receipt, catalog=sha(encode(sorted(rows,key=encode))),
                                         rejected=len(rows)-len(eligible), reasons=dict(counts),
                                         eligible=sorted(eligible,key=encode)))


def sample(rows, seed):
    def rank(kind, value):
        return hmac.digest(seed, encode(["holdout-v1",kind,value]), "sha256").hex()
    # Draw families first so adding examples to a family cannot move it earlier.
    def order(r):
        return rank("family", key(r["family"].split("/")[-1])), rank("sketch", r["sha256"]), encode(r)
    chosen = []
    for row in sorted(rows, key=order):
        if not collisions(row, index(chosen)):
            chosen.append(row)
        if len(chosen) == COUNT:
            return chosen, [rank("slot", row) for row in chosen]
    raise ValueError("cannot fill 20 disjoint slots; record infeasibility, no reroll")


def draw(work, screen_digest, seed_file):
    frame = read(work/"screen.json", screen_digest)
    reg = read(work/"registration.json", frame["registration"])
    require(pipeline() == reg["pipeline"], "pipeline changed")
    seed = seed_file.read_bytes()
    require(len(seed) == 32 and sha(seed) == reg["plan"]["seed_sha256"], "seed commitment")
    rows, slots = sample(frame["eligible"], seed)
    return rows, dict(registration=frame["registration"], screen=screen_digest, slots=slots)


def slot_path(work, slot, phase):
    require(type(slot) is int and 1 <= slot <= COUNT, "slot range")
    return work/f"{slot:02}.{phase}.json"


def begin(work, receipt, seed, snapshots, slot):
    selection = read(work/"selection.json", receipt)
    rows, fresh = draw(work, selection["screen"], seed)
    require(selection == fresh, "selection changed")
    path = slot_path(work,slot,"start")
    row = rows[slot-1]
    verify_source(snapshots, row)
    record = dict(selection=receipt, slot=slot, token=selection["slots"][slot-1], started=now())
    # Create the start record before exposing any candidate identity.
    start = save(path, record)
    save(slot_path(work,slot,"reveal"), dict(start=start, source=row))
    return start


def finish(work, start, slot, outcome, evidence, seconds):
    state = read(slot_path(work,slot,"start"), start)
    selection = read(work/"selection.json", state["selection"])
    require(state["slot"] == slot and selection["slots"][slot-1] == state["token"], "wrong slot")
    require(outcome in OUTCOMES and type(seconds) is int and seconds >= 0, "invalid outcome")
    plan = read(work/"registration.json",selection["registration"])["plan"]
    require(outcome != "pass" or seconds <= plan["timeout_s"], "outside time budget")
    raw = evidence.read_bytes()
    require(raw.strip(), "empty evidence")
    return save(slot_path(work,slot,"first"), dict(start=start, slot=slot, finished=now(),
                outcome=outcome, elapsed_s=seconds, evidence_sha256=sha(raw)))


def audit(work, receipt):
    """Inventory only. Compare returned receipts with the independent journal."""
    sel = read(work/"selection.json", receipt)
    require(len(set(sel["slots"])) == len(sel["slots"]) == COUNT, "invalid draw")
    records = []
    for slot, token in enumerate(sel["slots"], 1):
        start = slot_path(work, slot, "start")
        first = slot_path(work, slot, "first")
        item = dict(slot=slot, state="unopened")
        if start.exists():
            raw = start.read_bytes()
            record = decode(raw)
            require((record["slot"], record["selection"], record["token"]) == (slot,receipt,token),
                    "invalid start")
            item.update(start=sha(raw), state="started")
        if first.exists():
            raw = first.read_bytes()
            record = decode(raw)
            require(start.exists() and record["start"] == item["start"] and record["slot"] == slot
                    and record["outcome"] in OUTCOMES, "invalid first attempt")
            item.update(first=sha(raw), state="recorded")
        records.append(item)
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    commands = parser.add_subparsers(dest="stage", required=True)
    registration = commands.add_parser("register")
    registration.add_argument("plan", type=Path)
    registration.add_argument("--environment", type=Path, required=True)
    inventory = commands.add_parser("audit")
    screening = commands.add_parser("screen")
    screening.add_argument("catalog", type=Path)
    drawing = commands.add_parser("draw")
    first = commands.add_parser("begin")
    last = commands.add_parser("finish")
    for cmd in (screening,drawing,first,last,inventory):
        cmd.add_argument("--receipt", required=True)
    for cmd in (screening,first):
        cmd.add_argument("--snapshots", required=True, type=Path)
    for cmd in (drawing,first):
        cmd.add_argument("--seed", required=True, type=Path)
    for cmd in (first,last):
        cmd.add_argument("--slot", required=True, type=int)
    last.add_argument("--outcome", required=True, choices=OUTCOMES)
    last.add_argument("--evidence", required=True, type=Path)
    last.add_argument("--seconds", required=True, type=int)
    args = parser.parse_args()
    root = args.work
    if args.stage == "register":
        receipt = register(root, read(args.plan), args.environment)
    elif args.stage == "audit":
        print(json.dumps(audit(root,args.receipt), indent=2))
        return
    elif args.stage == "screen":
        receipt = screen(root, args.receipt, args.catalog, args.snapshots)
    elif args.stage == "draw":
        _, record = draw(root, args.receipt, args.seed)
        receipt = save(root/"selection.json", record)
    elif args.stage == "begin":
        receipt = begin(root, args.receipt, args.seed, args.snapshots, args.slot)
    else:
        receipt = finish(root, args.receipt, args.slot, args.outcome, args.evidence, args.seconds)
    print(receipt)


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError):
        raise SystemExit("Offline input unavailable or output already exists.") from None
