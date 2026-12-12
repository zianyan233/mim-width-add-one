#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -r -- "$tmp"' EXIT
for name in operators quartets; do
    python3 -B "$name.py" | tee "$tmp/$name.json"
    cmp "$tmp/$name.json" "$name.json"
done
