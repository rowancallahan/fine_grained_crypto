#!/usr/bin/env python3
"""n-key bit-serial slice with natural dead-flag state: inputs d_1..d_n (dead), k_1..k_n -> m=max bit, d_i'.
Reachable states: not all dead. usage: slicen.py basis n [smin] [smax]  (ascending exact search; prints first SAT)"""
import sys, json, time
from cellsat import synth_min, synth_size, check
basis, n = sys.argv[1], int(sys.argv[2]); smin = int(sys.argv[3]) if len(sys.argv) > 3 else 0
smax = int(sys.argv[4]) if len(sys.argv) > 4 else 30
spec = {}
for d in range(1 << n):
    if d == (1 << n) - 1: continue
    for k in range(1 << n):
        m = int(any(((k >> i) & 1) and not ((d >> i) & 1) for i in range(n)))
        nd = [((d >> i) & 1) | (m & (1 - ((k >> i) & 1))) for i in range(n)]
        spec[d | (k << n)] = [m] + nd
for s in range(smin, smax+1):
    t = time.time(); r = synth_size(basis, 2*n, spec, s, n+1)
    print(basis, n, s, 'SAT' if r else 'UNSAT', round(time.time()-t, 1), flush=True)
    if r:
        assert check(2*n, spec, *r); json.dump({'basis': basis, 'n': n, 's': s, 'gates': r[0], 'outputs': r[1]}, open(f'slice_{basis}_{n}.json', 'w')); break
