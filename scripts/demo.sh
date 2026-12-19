#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
./rattle2rust translate examples/max.rt
for arch in rv32im rv32imc; do
    for name in bounded max mac; do
        ./rattle2rust verify "examples/$name.rt" --target "$arch" "$@"
    done
done
