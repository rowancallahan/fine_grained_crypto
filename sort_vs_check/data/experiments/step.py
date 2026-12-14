#!/usr/bin/env python3
"""Search minimal MSB-first state-machine step circuits for sort(2,w). State in 2 bits (p,q), codes for (eq,lt,gt)."""
import itertools, sys
from synth import synth
def rows_for(codes, first=False, last=False):
    eq, lt, gt = codes
    rows = []
    states = [eq] if first else [eq, lt, gt]
    for st in states:
        for a in (0,1):
            for b in (0,1):
                if st == eq: mn, mx = a&b, a|b; nx = eq if a==b else (lt if a<b else gt)
                elif st == lt: mn, mx, nx = a, b, lt
                else: mn, mx, nx = b, a, gt
                outs = (mn, mx) if last else (mn, mx, nx[0], nx[1])
                rows.append(((st[0], st[1], a, b), outs))
    return rows
if __name__ == '__main__':
    codes_all = [(0,0),(0,1),(1,0),(1,1)]
    seen = set()
    for perm in itertools.permutations(codes_all, 3):
        # canonical up to swapping lt/gt? not symmetric in problem (a vs b) but symmetric by relabel; keep all
        for kind in ('mid','first','last'):
            rows = rows_for(perm, first=kind=='first', last=kind=='last')
            if kind=='last':
                # state outputs absent; rows only care on valid states
                pass
            for s in range(1, 12):
                r = synth(4, rows, s, tlim=60)
                if r == 'unk': print(perm, kind, s, 'unk', flush=True); continue
                if r is not None:
                    print(perm, kind, s, r, flush=True); break
