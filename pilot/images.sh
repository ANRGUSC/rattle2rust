#!/usr/bin/env bash
# Optional follow-on using the tools built by pilot/run.sh.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
source "$root/pins.env"
base=$(cd "${1:?Supply the run.sh build directory}" && pwd)
rattle=$(cd "${RATTLE_DIR:-$root/../rattle}" && pwd)
rv=$(cd "${RV2LEAN_DIR:-$root/../rv2lean}" && pwd)
[[ $(git -C "$rv" rev-parse HEAD) = "$RV2LEAN" && $(git -C "$rattle" rev-parse HEAD) = "$RATTLE" ]]
antt=$rattle/antt
work=$(mktemp -d "$base/images.XXXXXXXX")
echo "Image workspace $work"
cd "$work"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
LEAN_SYSROOT=$(lean --print-prefix)
export LEAN_SYSROOT LEAN_PATH=$work:$rv/.lake/build/lib/lean LEAN_STACK_SIZE_KB=2000000
export TR_THREADS=2 JOBS=1 PATH=$antt/target/release:$PATH PYTHONDONTWRITEBYTECODE=1
python3 - "$root" <<'PY'
import csv, re, sys, zipfile
from pathlib import Path
source = Path(sys.argv[1]) / "diverse"
with (source / 'benchmark.tsv').open() as f:
    ids = [r["id"] for r in csv.DictReader(f, delimiter="\t")]
expected = {f"Kernel_app_{n}_{a}.correspondence" for n in ids for a in ("rv32im", "rv32imc")}
with zipfile.ZipFile(source / 'certificates.zip') as z:
    modules = [z.read(k).decode() for k in sorted(z.namelist()) if k.endswith(".lean")]
text = "import RV2Lean.Rules\n" + "\n".join(m.removeprefix("import RV2Lean.Rules\n") for m in modules)
targets = re.findall(r"^#print axioms (Kernel_app_\w+\.correspondence)$", text, re.M)
if len(targets) != 200 or set(targets) != expected:
    raise ValueError(f"Incomplete or unexpected Lean targets {sorted(expected-set(targets))[:6]}")
Path("App.lean").write_text(text)
Path("names").write_text("\n".join(targets) + "\n")
PY
"$LEAN_SYSROOT/bin/lean" -j 2 -E hasSorry -o App.olean App.lean > lean.log
mapfile -t targets < names
roots=()
for name in "${targets[@]}"; do roots+=(-r "$name"); done
"$base/lean/dump" "$work/lean.dump" -i App "${roots[@]}"

# The six largest decoder proofs exhausted available resources together.
# Keep the full export, and run the other 194 as a separately audited group.
mv names all-names
grep -Ev '^Kernel_app_(sample|checksum|pid)_rv32imc?\.correspondence$' all-names > names
[[ $(wc -l < names) = 194 ]]
mapfile -t targets < names
mkdir "$work/out"
cp -r "$base/base" "$work/base"
TR_OV=$base/overrides.dump "$base/target/release/tr" run "$work/lean.dump" "$work/out" "$work/base" "${targets[@]}"
python3 "$antt/mathlib/tools/check.py" "$work" "$antt" --all | tee check.log
python3 "$root/pilot/image_audit.py"

# Leave the images, blocks, theorem statements and correspondence proofs unchanged.
# Factor only the six large checked proofs into packet lemmas, in a distinct module search path.
mkdir -p "$work/packets/out"
cd "$work/packets"
export LEAN_PATH=$PWD:$rv/.lake/build/lib/lean TR_THREADS=1 BATCH_MB=1
grep -E '^Kernel_app_(sample|checksum|pid)_rv32imc?\.correspondence$' ../all-names > names
[[ $(wc -l < names) = 6 ]]
python3 "$root/pilot/split_decoder.py" ../App.lean
"$LEAN_SYSROOT/bin/lean" -j 1 -E hasSorry -o App.olean App.lean > lean.log
mapfile -t targets < names
roots=()
for name in "${targets[@]}"; do roots+=(-r "$name"); done
"$base/lean/dump" "$PWD/lean.dump" -i App "${roots[@]}"
cp -r "$base/base" "$PWD/base"
TR_OV=$base/overrides.dump "$base/target/release/tr" run "$PWD/lean.dump" "$PWD/out" "$PWD/base" "${targets[@]}"
python3 "$antt/mathlib/tools/check.py" "$PWD" "$antt" --all | tee check.log
python3 "$root/pilot/image_audit.py"
