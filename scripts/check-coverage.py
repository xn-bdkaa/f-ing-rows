#!/usr/bin/env python3
"""Check that every branch ID in a coverage file's inventory is tested, and every test tag is
in the inventory (docs/prototype-plan.md). Usage: check-coverage.py RowModules/ProtoRowsCoverage.lean"""
import re, sys
s = open(sys.argv[1]).read()
head, body = s.split('-/', 1)
inv = set(re.findall(r'\[([a-z][a-z0-9.]*)\]', head.split('## Findings')[0]))
used = set(re.findall(r'-- \[([a-z][a-z0-9.]*)\]', body))
print(f"inventory {len(inv)}, tested {len(used & inv)}")
if inv - used: print("untested:", sorted(inv - used))
if used - inv: print("not in inventory:", sorted(used - inv))
sys.exit(1 if inv ^ used else 0)
