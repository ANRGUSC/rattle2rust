#!/usr/bin/env bash
# Optional RUSTC_WRAPPER for the pinned nightly. Reduce peak memory in antt-elab only.
set -eu
if [[ " $* " == *" --crate-name antt_elab "* ]]; then
    export _RJEM_MALLOC_CONF="narenas:1,dirty_decay_ms:0,muzzy_decay_ms:0"
    export MALLOC_CONF="$_RJEM_MALLOC_CONF"
    exec "$@" -Zthreads=1 -Zmir-opt-level=0 -Zunstable-options --jobs-backend=1 -Zfewer-names=yes
fi
exec "$@"
