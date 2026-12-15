#!/usr/bin/env python3
"""Ascending-size search per (basis,n,w); 120 s cap per solver call. Appends to results.jsonl.
usage: driver.py CAP basis:n:w ..."""
import sys, json, subprocess
from maxsat import run
cap = float(sys.argv[1])
def one(spec):
    basis, n, w = spec.split(':'); n = int(n); w = int(w)
    s = n*w - 1
    while True:
        r = run(basis, n, w, s, cap)
        open('results.jsonl', 'a').write(json.dumps(r) + '\n')
        print(spec, s, r['result'], r['time'], flush=True)
        if r['result'] != 'UNSAT': return
        s += 1
        if s > 60: return
if __name__ == '__main__':
    for sp in sys.argv[2:]: one(sp)
