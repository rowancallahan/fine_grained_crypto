#!/usr/bin/env python3
"""Exact NF of the clamp family (one free key, n-1 spread constants) by SAT, all spreads a, both metrics.
usage: sat_clamp.py n w [mode...]   prints per a: classes, NF_N (b2), NF_M (nand), as [L,U] with 120 s cap."""
import sys, itertools, json
sys.path.insert(0, '.')
from lk import *
n, w = int(sys.argv[1]), int(sys.argv[2]); modes = sys.argv[3:] or ['b2', 'nand']
res = {}
for a in itertools.combinations(range(0, (1 << w)), n - 1):
    if a[0] == 0 and False: continue
    tts = clamp_tts(a, n, w)
    row = {}
    for mode in modes:
        T = prep_targets(tts, w, mode)
        row[mode] = (len(T),) + minsize(T, w, mode, hi=60, cap=120)
    res[str(a)] = row
    print(a, row, flush=True)
for mode in modes:
    mx = max(r[mode][1] for r in res.values())
    print(f"MAX over a of {mode}: L={mx} ; argmax:", [a for a, r in res.items() if r[mode][1] == mx][:5], "U values:", sorted(set(r[mode][2] for r in res.values() if r[mode][2] is not None))[-3:])
json.dump(res, open(f"sat_clamp_{n}_{w}.json", "w"))
