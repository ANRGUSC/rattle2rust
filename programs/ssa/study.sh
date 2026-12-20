#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
for split in "${@:-dev}"; do
    case $split in dev|held) ;; *) echo 'use dev or held' >&2; exit 2 ;; esac
    python programs/ssa/frontend.py "$split"
    diff -u "programs/ssa/$split-ir.json" "build/ssa/$split-ir.json"
    python programs/ssa/translate.py "$split"
    python programs/ssa/compile.py "$split"
    python programs/ssa/run.py "$split"
    diff -u "programs/ssa/$split-results.json" "build/ssa/$split-results.json"
    python programs/ssa/validate.py "$split"
    diff -u "programs/ssa/$split-static.json" "build/ssa/$split-static.json"
done
