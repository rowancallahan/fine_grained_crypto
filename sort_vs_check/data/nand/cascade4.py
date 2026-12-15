#!/usr/bin/env python3
"""Provable part of the cascade: the n top outputs T_1..T_n (column-only, non-atom, distinct) die, and so do the
non-atom inputs of their gates (T=NAND(u,v) restricted to 0 forces u=v=1).  Count |outs| + |non-atom inputs not among outs|."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cascade import *
base = os.path.dirname(os.path.abspath(__file__)); seen = set()
for name, n, w, g, o in all_circuits(base):
    if n*w > 12 or n < 2 or w < 2 or not verify(n, w, g, o): continue
    key = (n, w, tuple(g), tuple(o))
    if key in seen: continue
    seen.add(key); N = n*w; ins, full = tts(N)
    v = list(ins)
    for a, b in g: v.append(full ^ (v[a] & v[b]))
    atoms = {0, full} | set(ins)
    top = [o[i*w] for i in range(n)]        # output wires of the top bits
    T = {v[x] for x in top}
    inp = set()
    for x in top:
        if x >= N:
            for u in g[x-N]: 
                if v[u] not in atoms: inp.add(v[u])
    print('%-45s n=%d w=%d distinctT=%d inputs-not-atom=%d inputs-not-T=%d total=%d  (n+1=%d, 5(n-1)+1=%d)' % (name[-45:], n, w, len(T), len(inp), len(inp-T), len(T|inp), n+1, 5*(n-1)+1))
