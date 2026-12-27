#!/bin/sh
# Run the search with a memory limit: without one it can take the whole machine down.
cd "$(dirname "$0")" && exec systemd-run --user --wait --pipe --collect -q -p MemoryMax=${MEM:-2G} -p MemorySwapMax=0 -p RuntimeMaxSec=${MAX:-1h} \
  --working-directory="$PWD" "$(command -v python3)" ${PROG:-search.py} "$@"
