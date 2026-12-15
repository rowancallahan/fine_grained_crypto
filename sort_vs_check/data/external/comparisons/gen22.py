#!/usr/bin/env python3
"""(2,2) sorters of size 9 (existing 165 structural samples), 10, 11 (SAT struct enumeration, time capped; 2-min per SAT call)."""
import sys, os, json
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(H, '..', '..', 'experiments')); sys.path.insert(0, H)
import satenum as se
out = {9: json.load(open(os.path.join(H, '..', '..', 'experiments', 'circs_2_2_9.json')))}
for s in (10, 11):
    out[s] = []
    for c in se.enumerate_circuits('sort', 2, 2, s, mode='struct', maxn=400, tlimit=110, extra=0):
        if c is None: break
        out[s].append(c)
    print(s, len(out[s]), flush=True)
json.dump({str(k): v for k, v in out.items()}, open(os.path.join(H, 'sorters_2_2.json'), 'w'))
