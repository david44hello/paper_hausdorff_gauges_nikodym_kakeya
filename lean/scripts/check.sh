#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

if [[ $# == 1 && $1 == --test ]]; then
    exec python3 -B scripts/audit.py --test
elif (( $# )); then
    echo 'Usage: scripts/check.sh [--test]' >&2
    exit 2
fi

for input in lean-toolchain lakefile.toml lake-manifest.json Gauges.lean RegistrySolution.lean \
             RegistryChallenge.lean comparator.json CLAIM_MAP.tsv AUDIT.md FROZEN_STATEMENTS_SHA256SUMS; do
    [[ -s $input ]] || { echo "Missing or empty file: $input" >&2; exit 1; }
done
(
    cd ..
    if command -v sha256sum >/dev/null; then
        sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
    else
        shasum -a 256 -c lean/FROZEN_STATEMENTS_SHA256SUMS
    fi
)
python3 -B scripts/audit.py --scan

mathlib=.lake/packages/mathlib
if [[ ! -f $mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake/packages || -L $mathlib ]]; then
        echo 'Mathlib.olean is missing from the linked package cache.' >&2
        exit 1
    fi
    lake exe cache get
fi
# The audit builds Gauges, RegistrySolution and RegistryChallenge before querying Lean.
python3 -B scripts/audit.py
