#!/usr/bin/env bash
# Always build the observer and regression fixture. If the original generated
# image is present, check that image too. Use --require-model to forbid skips.
set -euo pipefail
cd "$(dirname "$0")/../.."
if (( $# > 1 )) || [[ $# == 1 && $1 != --require-model ]]; then
    echo "Usage: bash programs/ssa/replay-retry.sh [--require-model]" >&2
    exit 2
fi

model=build/ssa/073/retry.json
# Pinned by programs/ssa/retry.py after both texts and startup state are checked.
digest=4ad4b4112b8c0e5e316e89ebb42cc998923fdd54e5ced50d79291c2e1125d814
check_model() {
    printf '%s  %s\n' "$digest" "$model" | sha256sum --check -
}
available=false
if [[ -e $model ]]; then
    check_model
    available=true
elif (( $# == 1 )); then
    echo "Missing $model. Generate it with programs/ssa/retry.py after building sketch 73." >&2
    exit 1
fi

export LEAN_PATH="$PWD/build/retry-proof"
mkdir -p "$LEAN_PATH"
build_module() {
    "${LEAN:-lean}" -j1 -s 65536 -o "$LEAN_PATH/${1##*/}.olean" "programs/$1.lean"
}
for file in Exec Compile image/Image io/Agreement io/RV ssa/Retry ssa/RetrySearch; do
    build_module "$file"
done
"${LEAN:-lean}" -j1 -s 65536 programs/ssa/RetryFixture.lean

if [[ $available == true ]]; then
    build_module ssa/RetryCase
    "${LEAN:-lean}" -j1 -s 65536 programs/ssa/RetryCompletion.lean
    build_module ssa/RetryPhases
    check_model
    echo "Sketch 73 verified through paired setup return after arbitrary retry delays."
else
    echo "Skipped sketch 73 image proof ($model absent). Protocol and fixture passed."
fi
