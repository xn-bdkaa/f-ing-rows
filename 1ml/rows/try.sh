#!/bin/sh
# Read one program per line; print the result of each.
cd "$(dirname "$0")/.."; d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
while IFS= read -r p; do printf '%s\n' "$p" > "$d/t.1ml"; echo "$p"
timeout 20 ./1ml -c -r prelude.1ml "$d/t.1ml" 2>&1 | grep -v '^Called\|^Raised\|^Re-raised' | tail -1 | cut -c1-${W:-300} | sed 's/^/    /'; done
