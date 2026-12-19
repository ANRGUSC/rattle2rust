#!/usr/bin/env bash
# Adapted from Rattle antt/mathlib/tools/run.sh for two custom declarations.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
set -euo pipefail
pilot=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$pilot")
source "$root/pins.env"
rattle=$(cd "${RATTLE_DIR:-$root/../rattle}" && pwd)
if [[ $(git -C "$rattle" rev-parse HEAD) != "$RATTLE" ]] ||
   [[ -n $(git -C "$rattle" status --porcelain -- antt) ]]; then
    echo "Expected a clean antt checkout at Rattle $RATTLE" >&2
    exit 1
fi
antt=$rattle/antt
tr=$antt/mathlib/tools/translate
mkdir -p "$root/build"
work=$(mktemp -d "$root/build/lean-antt.XXXXXXXX")
echo "Pilot workspace $work"
cd "$antt/mathlib"
for bin in antt antt-core; do
    [[ -x "$antt/target/release/$bin" ]] || { echo "Build $bin first" >&2; exit 1; }
done
export PATH="$antt/target/release:$PATH" PYTHONDONTWRITEBYTECODE=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
LEAN_SYSROOT=$(lean --print-prefix)
export LEAN_SYSROOT LEAN_PATH="$work/lean" LEAN_STACK_SIZE_KB=2000000 TR_THREADS=2 JOBS=2
lean=$LEAN_SYSROOT/bin/lean
"$lean" --version | grep -F 'version 4.35.0,'
antt --version
mkdir "$work/lean" "$work/out"
dump=$work/lean/dump
(cd "$tr/lean" && "$lean" -c "$work/lean/Dump.c" Dump.lean &&
    "${lean}c" -O2 -o "$dump" "$work/lean/Dump.c" dump.c)
cargo build --locked --release --quiet --manifest-path "$tr/Cargo.toml" --target-dir "$work/target"
cp -rL "$tr/base" "$work/base"
(cd "$work/base" && "$lean" -o "$work/lean/TrOv.olean" TrOv.lean)
(cd "$pilot" && "$lean" -E hasSorry -o "$work/lean/Pilot.olean" Pilot.lean) | tee "$work/lean.log"
"$dump" "$work/overrides.dump" -a TrOv
"$dump" "$work/lean.dump" -i Pilot -r Pilot.checks -r Pilot.checks_direct
targets=(Pilot.checks Pilot.checks_direct)
TR_OV=$work/overrides.dump "$work/target/release/tr" run "$work/lean.dump" "$work/out" "$work/base" "${targets[@]}"
python3 tools/check.py "$work" "$antt" "${targets[@]}" | tee "$work/translation.log"

# Mount a copy of this project's already generated AnTT evidence.
cd "$work"
export ANTT_CACHE_DIR=$work/bridge-cache
mkdir -p connect/src study/src
cp "$pilot/Bridge.antt" connect/src/Lib.antt
cp "$root/evidence/contracts/src/Lib.antt" study/src/
python3 - <<'PY'
from pathlib import Path
import json
project = json.loads(Path('top/antt-project.json').read_text())
project['name'] = 'pilot'
project['mounts']['ContractStudy'] = str(Path('study').resolve())
project['axioms'] = ['Prim.Axiom.lem']
Path('connect/antt-project.json').write_text(json.dumps(project))
project['name'] = 'ContractStudy'
del project['mounts']['ml'], project['mounts']['ContractStudy'], project['axioms']
Path('study/antt-project.json').write_text(json.dumps(project))
PY
(cd connect && antt check -j 2 --step-limit 500000000 src)
antt-core --kernel both --allow-native-ext nat --allow-axioms Prim.Axiom.ac,Prim.Axiom.lem,ml.Base.Choice.eps \
    --show ml.Pilot.checks --show ml.Pilot.checks_direct --show pilot.by_rewrite \
    --show pilot.by_reduction --show pilot.contract_checks --hashes "$ANTT_CACHE_DIR" > bridge.log

# A separate source and cache keep the positive evidence intact.
cp -r connect negative
sed '/^pub by_reduction/s/3 + 8/3 + 9/' connect/src/Lib.antt > negative/src/Lib.antt
if (cd negative && ANTT_CACHE_DIR=$work/negative-cache antt check -j 2 --step-limit 500000000 src) > negative.log 2>&1; then
    echo "AnTT accepted the wrong constant" >&2
    exit 1
fi
grep -F 'TypeMismatch: in `by_reduction`' negative.log
python3 "$pilot/audit.py"

# Translate original generated Lean declarations in a fresh, independent project.
rv=$(cd "${RV2LEAN_DIR:-$root/../rv2lean}" && pwd)
[[ $(git -C "$rv" rev-parse HEAD) = "$RV2LEAN" && -f "$rv/.lake/build/lib/lean/RV2Lean/Rules.olean" ]] ||
    { echo "Build RV2Lean.Rules at $RV2LEAN first" >&2; exit 1; }
export LEAN_PATH=$work/lean:$rv/.lake/build/lib/lean
archive=$work/archive
mkdir -p "$archive/out"
cp -r "$work/base" "$archive/base"
(cd "$root/evidence/contracts" && "$lean" -E hasSorry -o "$work/lean/rv32im.olean" rv32im.lean) > "$archive/lean.log"
names=()
roots=()
for n in checks is_at_most is_at_least through_big_endian swap_halves through_memory_order \
         has_flag word_above half_way lower_row alike only_if alone latter; do
    for part in domain relation; do
        name="Archive_Cert_${n}_rv32im.Cert_${n}_rv32im.${n}_${part}_reflects"
        names+=("$name")
        roots+=(-r "$name")
    done
done
"$dump" "$archive/lean.dump" -i rv32im "${roots[@]}"
TR_OV=$work/overrides.dump "$work/target/release/tr" run "$archive/lean.dump" "$archive/out" "$archive/base" "${names[@]}"
unset ANTT_CACHE_DIR
python3 "$antt/mathlib/tools/check.py" "$archive" "$antt" "${names[@]}" > "$archive/translation.log"
python3 - "${names[@]}" <<'PY'
from pathlib import Path
import re
import sys
lean = " ".join(Path("archive/lean.log").read_text().split())
report = Path("archive/translation.log").read_text()
for name in sys.argv[1:]:
    if f"'{name}' depends on axioms: [propext, Quot.sound]" not in lean:
        raise SystemExit(f"Unexpected Lean axiom report for {name}")
    decl = name.split(".")[-1]
    if not re.search(rf'^-- {re.escape(name)}\n"ml\.rv32im\.{decl}" : .*\n-- it rests on .*axioms: "Prim.Axiom.lem"$', report, re.M):
        raise SystemExit(f"Missing AnTT result or unexpected axioms for {name}")
if "PASSED: 254 of 254 declarations" not in report:
    raise SystemExit("Incomplete translation of archived declarations")
print(report.splitlines()[-1])
print("Archive passed for 28 reflection theorems across 14 RV32IM contracts")
PY
