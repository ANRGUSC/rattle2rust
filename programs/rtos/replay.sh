#!/usr/bin/env bash
# Check the committed Queue extraction without a cross compiler or emulator.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_PATH="$PWD/build/qbridge"
mkdir -p "$LEAN_PATH"
for file in Exec Compile Concurrent Segments image/{Image,Open,Fifo} \
            rtos/{Source,Pipeline,Bridge,Payload,Tasks,Schedule,Rounds,Branches,Callbacks,Ring}; do
    "${LEAN:-lean}" -j1 -s 65536 -o "$LEAN_PATH/${file##*/}.olean" "programs/$file.lean"
done
