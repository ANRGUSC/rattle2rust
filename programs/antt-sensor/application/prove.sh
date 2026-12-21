#!/usr/bin/env bash
# Run in a disposable pinned compiler workspace, never in the source checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${RATTLE_WORKSPACE:?expected upstream rattle/}"
test "$(git rev-parse HEAD)" = 3237c1496bb7566637d2bacf51c67d8c984d4e56
git diff --quiet HEAD -- .
echo 'f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0  build/rattle' | sha256sum -c -
out="${STREAM_OUT:?expected fresh output directory}"
mkdir "$out"
pkg=examples/stream_integrator
mkdir "$pkg"
mkdir "$pkg/src" "$pkg/proofs"
cat "$here/../src/lib.rt" "$here/stream.rt" > "$pkg/src/lib.rt"
cp "$here/BUILD.bazel" "$pkg/"
cp "$here/../proofs/Lib.antt" "$pkg/proofs/"
cp "$pkg/src/lib.rt" "$out/"
bazel build --jobs=1 --nokeep_going --verbose_failures "//$pkg:stream_integrator" 2>&1 | tee "$out/build.log"
cmp "$pkg/src/lib.rt" "$out/lib.rt"
for stage in contracts theorem typing; do
    file="bazel-bin/$pkg/stream_integrator.$stage"
    test -s "$file"
    cp -L "$file" "$out/"
done
(cd "$out" && sha256sum lib.rt stream_integrator.* | tee SHA256SUMS)
