#!/usr/bin/env bash
# Explicit opt-in helper for the approved destination. Never overwrite existing work.
set -euo pipefail
cd "$(dirname "$0")/.."
slug=ANRGUSC/rattle2rust
url=https://github.com/ANRGUSC/rattle2rust.git
gh auth status --hostname github.com >/dev/null
if ! gh repo view "$slug" --json nameWithOwner >/dev/null 2>&1; then
    gh repo create "$slug" --private --description "Translate scalar Rattle to no_std Rust and validate RV32 machine code with RV2Lean"
fi
test "$(gh repo view "$slug" --json visibility --jq .visibility)" = PRIVATE
heads=$(git ls-remote --heads "$url")
test -z "$heads"
git push "$url" refs/heads/main:refs/heads/main
test "$(git ls-remote "$url" refs/heads/main | cut -f1)" = "$(git rev-parse main)"
