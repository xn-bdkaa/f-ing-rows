#!/bin/sh
cd "$(dirname "$0")/.." && rows/ocaml.sh make 2>&1 | grep -A8 "^File" | grep -B3 -A6 "^Error" | head -40
