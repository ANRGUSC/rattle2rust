#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source pins.env
# Overlap the Rust download with Python and Lean setup only on Actions.
rust_pid=
if [[ ${GITHUB_ACTIONS:-} == true ]]; then
    rustup toolchain install 1.90.0 --profile minimal \
        --target riscv32im-unknown-none-elf,riscv32imc-unknown-none-elf &
    rust_pid=$!
    trap 'wait "$rust_pid" || true' EXIT
fi
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -e .
if [[ -z $rust_pid ]]; then
    rustup toolchain install 1.90.0 --profile minimal
    rustup target add --toolchain 1.90.0 riscv32im-unknown-none-elf riscv32imc-unknown-none-elf
fi
get_source(){
    local url=$1 dir=$2 sha=$3
    if [[ ! -d "$dir" ]]; then
        git init "$dir"
        git -C "$dir" remote add origin "$url"
        git -C "$dir" fetch --depth=1 origin "$sha"
        git -C "$dir" checkout --detach FETCH_HEAD
    fi
    [[ "$(git -C "$dir" rev-parse HEAD)" == "$sha" ]] || { echo "Pin mismatch at $dir" >&2; exit 1; }
}
rvdir=$PWD/../rv2lean
get_source https://github.com/ANRGUSC/rv2lean.git "$rvdir" "$RV2LEAN"
(cd "$rvdir" && lake build RV2Lean.Layout)
if [[ -n ${rust_pid:-} ]]; then
    trap - EXIT
    wait "$rust_pid"
fi
if [[ "${1:-}" == --with-rattle || "${1:-}" == --corpus ]]; then
    get_source https://github.com/anthropics/rattle.git "$PWD/../rattle" "$RATTLE"
fi
if [[ "${1:-}" == --with-rattle ]]; then
    (cd ../rattle/antt && CARGO_PROFILE_RELEASE_LTO=off CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 CARGO_PROFILE_RELEASE_OPT_LEVEL=1 cargo build --locked --release -p antt -p antt-core -j1 --config 'profile.release.package.antt-elab.opt-level=0' --config 'profile.release.package.antt-elab.codegen-units=128')
fi
