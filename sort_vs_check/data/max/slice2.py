#!/usr/bin/env python3
"""n=2 bit-serial MSB-first slice: state in {EQ, A (a already wins), B (b already wins)} coded in 2 bits (all 24 injective codes).
inputs: state bits (s0,s1), a_j, b_j -> outputs: out_j, next state code (2 bits).  min over codes, per basis.
variants: mid slice (all outputs), last slice (out only), first slice (state=EQ known)."""
import itertools, json, sys
from cellsat import synth_min
res = {}
for basis in ('b2', 'nand'):
    best = None
    for code in itertools.permutations(range(4), 3):    # code[0]=EQ, code[1]=A, code[2]=B
        # input bits: index0,1 = state code bits (lsb first), 2 = a, 3 = b
        spec = {}
        for st in range(3):
            for a in (0, 1):
                for b in (0, 1):
                    if st == 0: out = a | b; nst = 0 if a == b else (1 if a else 2)
                    elif st == 1: out = a; nst = 1
                    else: out = b; nst = 2
                    c = code[st]; r = (c & 3) | (a << 2) | (b << 3)
                    nc = code[nst]
                    spec[r] = [out, nc & 1, (nc >> 1) & 1]
        r = synth_min(basis, 4, spec, 3, smax=14)
        print(basis, code, r[0] if r else None, flush=True)
        if r and (best is None or r[0] < best[0]): best = (r[0], code, r[1])
    res[basis] = best; print('BEST', basis, best[0], best[1], flush=True)
json.dump(res, open('slice2.json', 'w'))
