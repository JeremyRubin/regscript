#!/bin/sh
# Run from any directory. Stop at the first failed compiler or solver.
set -eu
cd "$(dirname "$0")"
python3 check_opcodes.py
for check in check_*.sh; do
    printf '\nChecking %s\n' "$check"
    sh "$check"
done
