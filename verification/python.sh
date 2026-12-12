#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -c 'import sys; sys.exit(0 if __debug__ else "Python assertions required")'
python3 torus_exact.py
cutlog=$(mktemp)
trap 'rm -f -- "$cutlog"' EXIT
python3 selector_exact.py > "$cutlog"
diff -u selector_exact.json "$cutlog"
echo "PASS: selector census through size six; 435 labelled tables, 30 monus cuts."
