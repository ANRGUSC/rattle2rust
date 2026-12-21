#!/usr/bin/env bash
# Install pinned compilation/replay inputs in an expendable directory; do not flash hardware.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
: "${PILOT_DEPS:?Set PILOT_DEPS to a scratch/cache directory for pinned public inputs}"
mkdir -p "$PILOT_DEPS"
PILOT_DEPS=$(cd "$PILOT_DEPS" && pwd)
[[ $(uname -s)/$(uname -m) == Linux/x86_64 ]] || { echo "Requires Linux x86_64" >&2; exit 1; }
export TMPDIR="${TMPDIR:-$PILOT_DEPS}"
mkdir -p "$TMPDIR"

fetch_pinned() {
    local dir=$1 url=$2 pin=$3
    if [[ ! -e "$dir/.git" ]]; then
        git init -q "$dir"
        git -C "$dir" remote add origin "$url"
    fi
    if ! git -C "$dir" cat-file -e "$pin^{commit}" 2>/dev/null; then
        git -C "$dir" fetch --depth 1 origin "$pin"
    fi
    if [[ $(git -C "$dir" rev-parse HEAD 2>/dev/null || true) != "$pin" ]]; then
        [[ -z $(git -C "$dir" status --porcelain) ]] || { echo "Dirty checkout: $dir" >&2; exit 1; }
        git -C "$dir" checkout -q --detach "$pin"
    fi
    [[ -z $(git -C "$dir" status --porcelain) ]] || { echo "Dirty checkout: $dir" >&2; exit 1; }
}
rattle_pin=3237c1496bb7566637d2bacf51c67d8c984d4e56
bridge_pin=76cfea5638109289ebdcaa2f68c9a9a379dcc4dd
export RATTLE_DIR="${RATTLE_DIR:-$PILOT_DEPS/rattle}" ANTT2LEAN_DIR="${ANTT2LEAN_DIR:-$PILOT_DEPS/antt2lean}"
fetch_pinned "$RATTLE_DIR" https://github.com/anthropics/rattle.git "$rattle_pin"
fetch_pinned "$ANTT2LEAN_DIR" https://github.com/ANRGUSC/antt2lean.git "$bridge_pin"

# Tool overrides allow already-installed matching versions (checked by reproduce.sh).
if [[ -z ${RUSTC:-} ]]; then
    rustup toolchain install 1.97.0 --profile minimal --target riscv32imc-unknown-none-elf
    export RUSTC=$(rustup which --toolchain 1.97.0 rustc)
fi
if [[ -z ${LEAN:-} || -z ${LLD:-} ]]; then
    lean_pin=leanprover/lean4:v4.37.1
    elan toolchain install "$lean_pin"
    export LEAN=$(ELAN_TOOLCHAIN="$lean_pin" elan which lean)
    export LLD="$(dirname "$LEAN")/ld.lld"
fi
if [[ -z ${QEMU:-} ]]; then
    archive="$PILOT_DEPS/qemu-riscv32.tar.xz"
    version=esp_develop_9.0.0_20240606
    base=https://github.com/espressif/qemu/releases/download/esp-develop-9.0.0-20240606
    expected=47120e826cfec7180db8cb611a7a4aed2e9b2191c2a739194f8ce085e63cdd8d
    if ! printf '%s  %s\n' "$expected" "$archive" | sha256sum --status -c -; then
        part=$(mktemp "$PILOT_DEPS/qemu.XXXXXX")
        curl -fLSs --retry 2 "$base/qemu-riscv32-softmmu-$version-x86_64-linux-gnu.tar.xz" -o "$part"
        printf '%s  %s\n' "$expected" "$part" | sha256sum -c -
        mv "$part" "$archive"
    fi
    # Re-extract the verified archive instead of trusting a mutable cached executable.
    edir=$(mktemp -d "$PILOT_DEPS/qemu-extracted.XXXXXX")
    tar -xf "$archive" -C "$edir"
    export QEMU="$edir/qemu/bin/qemu-system-riscv32"
fi
"$QEMU" --version >/dev/null || { echo "Install the QEMU host libraries (e.g. libslirp0 libsdl2-2.0-0 libgcrypt20)" >&2; exit 1; }

if [[ ! -x "$RATTLE_DIR/antt/target/release/antt" || ! -x "$RATTLE_DIR/antt/target/release/antt-core" ||
      ! -x "$RATTLE_DIR/antt/target/release/antt-export" ]]; then
    wrapper="$PILOT_DEPS/antt-serial-rustc"
    cat >"$wrapper" <<'RUSTC_WRAPPER'
#!/usr/bin/env bash
set -euo pipefail
if [[ " $* " == *" --crate-name antt_elab "* ]]; then
    export _RJEM_MALLOC_CONF="narenas:1,dirty_decay_ms:0,muzzy_decay_ms:0"
    export MALLOC_CONF="$_RJEM_MALLOC_CONF"
    exec "$@" -Zthreads=1 -Zmir-opt-level=0 -Zno-parallel-backend -Zfewer-names=yes
fi
exec "$@"
RUSTC_WRAPPER
    chmod +x "$wrapper"
    cargo="$(dirname "$RUSTC")/cargo"
    (
        cd "$RATTLE_DIR/antt"
        export RUSTC RUSTC_BOOTSTRAP=1 RUSTC_WRAPPER="$wrapper" CARGO_PROFILE_RELEASE_LTO=off
        export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 CARGO_PROFILE_RELEASE_OPT_LEVEL=1
        "$cargo" build --locked --release -p antt -p antt-core -p antt-export -j1 \
            --config profile.release.package.antt-elab.opt-level=0 \
            --config profile.release.package.antt-elab.codegen-units=128
    )
fi
bash "$here/reproduce.sh"
if [[ ${C3_EXAMPLE:-0} == 1 ]]; then
    python3 -B "$here/../antt-c3-example/check.py"
    if [[ ${C3_PROBE:-0} == 1 ]]; then
        export SEAL_CHECKER="${SEAL_CHECKER:-$PILOT_DEPS/antt-seals}"
        fetch_pinned "$SEAL_CHECKER" https://github.com/ANRGUSC/antt2lean.git b3d48d69b8efd55717fbc6755add0d7f9353b27d
        python3 -B "$here/../antt-sensor/seals.py" "$TMPDIR"/weighted-c3-*
        python3 -B "$here/../antt-sensor/receipt.py" "$TMPDIR"/weighted-c3-*
        zlib="$here/../antt-zlib/rv32"
        python3 -B "$zlib/test_rv32.py"
        "$LEAN" "$zlib/Capacity.lean"
        python3 -B "$zlib/run.py" "$RATTLE_DIR/rattle" "$TMPDIR/zlib-virt"
        python3 -B "$zlib/run.py" "$RATTLE_DIR/rattle" "$TMPDIR/zlib-c3" --c3
        python3 -B "$zlib/machine.py" "$RATTLE_DIR/rattle" "$TMPDIR/zlib-failure"
        if [[ -n ${RMT_SOURCE:-} ]]; then
            python3 -B "$here/../pulses/eot/check.py" --source "$RMT_SOURCE" --out "$TMPDIR/eot"
        fi
        python3 -B "$here/../antt-c3-board/paced/check.py" "$TMPDIR/uart-paced"
        python3 -B "$here/../antt-sensor/runtime_probe.py" "$TMPDIR"/weighted-c3-* | tee "$TMPDIR/runtime-probe.json"
        python3 -B "$here/../antt-c3-board/selftest.py" "$TMPDIR"/weighted-c3-*
        python3 -B "$here/../antt-c3-board/qemu_probe.py" "$TMPDIR"/weighted-c3-* | tee "$TMPDIR/qemu-probe.json"
    fi
fi
