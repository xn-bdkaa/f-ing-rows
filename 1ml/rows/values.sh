#!/bin/sh
# Check the value computed for `n' in each program of values.txt.
cd "$(dirname "$0")/.."; bin=${1:-./1ml}
dir=$(mktemp -d); trap 'rm -rf "$dir"' EXIT
grep -v '^#' "${VALUES:-rows/values.txt}" | while IFS='|' read -r var want prog; do
  want=$(echo $want); printf '%s\n' "$prog" > "$dir/v.1ml"
  got=$("$bin" $FLAGS -r prelude.1ml "$dir/v.1ml" 2>&1 | tail -1 | sed 's/ : [{?(].*//' | grep -oE "[[ ]n = [^],]*[],]" | tail -1 | sed 's/^. *n = //; s/[],]$//')
  [ "$got" = "$want" ] && echo "ok   $want" || echo "FAIL want $want got '$got': $prog"
done
