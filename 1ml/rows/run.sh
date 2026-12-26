#!/bin/sh
# Usage: rows/run.sh [binary] [flags]   (flag -c: check the generated Fomega program)
# Runs each case of cases.txt after the prelude; prints "ok" or the error.
cd "$(dirname "$0")/.."
bin=${1:-./1ml}; [ $# -gt 0 ] && shift
dir=$(mktemp -d); trap 'rm -rf "$dir"' EXIT
grep -v "^#" "${CASES:-rows/cases.txt}" | while IFS='|' read -r name prog; do
  printf '%s\n' "$prog" > "$dir/case.1ml"
  if timeout 20 "$bin" "$@" prelude.1ml "$dir/case.1ml" > "$dir/out" 2>&1; then res=ok
  else res="exit $?: $(grep -E 'case.1ml:|exception|malformed' "$dir/out" | tail -1 | sed 's/^.*case.1ml:[^ ]* //' | cut -c1-130)"; fi
  printf '%-11s %s\n' "$(echo $name)" "$res"
done
