# Preregistration protocol for 20 additional external sketches

**No cohort has been drawn. No holdout result is reported.** This protocol
keeps the original [100 programs](../../espbench/programs.json) and the
[second 100](../frozen.json) as exposed regression sets. Both include their
previous evaluation rows. Neither is eligible as new evidence.

## Before anyone searches for new sketches

The integration lead freezes a clean Git checkout, the complete evaluation
command, toolchain and environment lock, eligibility rules, success criterion,
timeout and rules for diagnosing prior exposure. The criterion must specify
which proof obligations, device assumptions, partial results and failures
count. A build alone cannot establish application equivalence. Record the
frozen commit and registration receipt with an independent witness.

Appoint an independent curator to assemble the frame and a second reviewer
to check provenance. Neither may repair the pipeline. Keep evaluator access
to candidates closed. A separate witness creates 32 random bytes, publishes
only their SHA-256 and withholds the bytes from the curator until the complete
screened frame has been committed. The seed stays secret from evaluators
through all first attempts.

Use Python 3.11+ and Git in the clean checkout. Keep `WORK`, inputs, snapshots,
locks and the evidence journal **outside** that checkout. `WORK` must be new
and private. Each step except `audit` prints one SHA-256 receipt. Have the
witness timestamp each receipt and retain it independently before advancing.
Local exclusive creation prevents accidental overwrites. It cannot establish
the time, identities, independence or absence of deleted attempts.

```sh
tool=programs/holdout/holdout.py
python3 -B "$tool" "$WORK" register plan.json --environment "$LOCK"
```

The plan is a JSON object with exactly the following fields.

| Field | Preregistered value |
| --- | --- |
| `curator`, `reviewer` | Distinct responsible identities |
| `frame_rule` | Search sources, dates, eligible licenses, single-file ESP32 Arduino scope, inclusion and exclusion policy |
| `prior_exposure_check` | Archives and team records checked for previous access, forks, ports and copied examples |
| `criterion`, `command` | Exact pass condition, invocation and required evidence |
| `timeout_s` | Positive integer first-run budget |
| `environment_sha256` | SHA-256 of the actual environment lock supplied above |
| `seed_sha256` | Witness commitment to the raw random bytes |

## Independent screening after freeze

Only now may the curator locate unseen external sources. Keep a complete
search log including declined cases, license checks, ambiguous family
assignments and exclusion reasons. The reviewer checks the original
project and fork history, substantial application behavior, copied or
renamed variants, prior team exposure and the declared family. Exclude
unresolved cases before committing the frame. A fixture or empty template
cannot be a substantive example. No trial builds, tool-guided filtering or
translation repairs are allowed during screening.

The private catalog is a JSON array. Each subject has the following fields,
plus a `review_sha256` on its catalog row.

| Field | Meaning |
| --- | --- |
| `repo`, `origin` | Lowercase owner/repository and upstream lineage root, identical for an independent project |
| `revision`, `path` | Full Git commit and exact relative path of the sole .ino |
| `blob`, `sha256` | Git blob ID and SHA-256 of the unmodified bytes |
| `family` | Canonical source family, including aliases identified by the independent review |
| `license` | Reviewed license identifier or reference |

Use complete local Git snapshots at `$SNAPSHOTS/owner/repository`. Put a
review file at `$SNAPSHOTS/reviews/<review_sha256>.json` whose exact bytes
give that digest. Its `subject` is the complete catalog row without
`review_sha256`. Its `reviewer` matches registration. The fields
`substantive`, `permitted`, `unseen`, `no_known_clones` and `family_checked`
must each be JSON true. Archive the review rationale and source provenance
with the witness. A Git object identifies bytes, while the reviewer must
verify the repository attribution and originality.

```sh
python3 -B "$tool" "$WORK" screen "$CATALOG" --receipt "$REG" --snapshots "$SNAPSHOTS"
```

The tool checks both frozen manifests against independent pinned digests,
then screens each row against each set. It excludes matching Git blobs,
paths, normalized names, repositories, fork origins or families. It also
derives the library family from Arduino library paths. Names and family
keys ignore punctuation and case. A nested family such as `ESP32/RMT`
also reserves `RMT`. Review is still necessary for substantive reuse with
different metadata. Eligible snapshots must contain the declared regular
file at that commit with both content digests. The tool reads Git objects
locally and never builds or executes candidates.

## Blind draw and first attempts

After the witness records the private `screen.json` digest, release the
committed seed to the curator. Do this once. Rank families with HMAC-SHA256
under the secret seed, then rank content within each family with a separate
label. Skip collisions with any selected row, including source SHA-256,
lineage, name and family. Take the first 20. If this deterministic pass
cannot fill 20 slots, publish the infeasibility and preserve the failed
registration. Never reroll the seed or silently replace a slot.

```sh
python3 -B "$tool" "$WORK" draw --receipt "$SCREEN" --seed "$SEED"
python3 -B "$tool" "$WORK" begin --receipt "$DRAW" --seed "$SEED" \
  --snapshots "$SNAPSHOTS" --slot 1
```

`selection.json` contains only the two upstream receipts and 20 opaque
tokens. Release only that file to the evaluation team. `begin` recomputes
the draw, checks the selected bytes again, writes `01.start.json`, then
creates a private `01.reveal.json`. Record the start receipt before delivery
to the independent runner. Run the registered command on the exact admitted
snapshot in an isolated evaluation environment. The sampler never launches
a command from the registration. Keep first-run evidence and environment
records for each slot, even after an interruption.

```sh
python3 -B "$tool" "$WORK" finish --slot 1 --receipt "$START" \
  --outcome "$OUTCOME" --seconds "$SECONDS_USED" --evidence "$LOG"
python3 -B "$tool" "$WORK" audit --receipt "$DRAW"
```

Repeat in slot order through 20. Terminal labels are `pass`, `fail`,
`unsupported`, `timeout`, `error`, `contaminated` and `withdrawn`. Elapsed
seconds are nonnegative integers, rounded up. Record the first observation,
including a failed launch or timeout. An interrupted start remains visible.
Use the incident record as evidence when the run produced no ordinary log.
The audit inventories unopened, started and recorded slots. Compare every
receipt to the witness journal. It performs no pass adjudication.

After all 20 first attempts, disclose the frame, exclusions, seed, frozen
environment and evidence for independent replay subject to license limits.
Keep the original denominator and disclose contamination. Report repair
commits, rerun results and person-time separately, with links to the first
receipts. Do not count selection, an execution attempt, or a repaired pass
as a first-run success.

## Safe regression test

```sh
python3 -B programs/holdout/test_holdout.py -v
```

The tests use both published manifests and only manufactured local Git
fixtures. They never search for new projects, register a real evaluation
or access an externally curated pool.
