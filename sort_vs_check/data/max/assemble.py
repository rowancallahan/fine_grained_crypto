#!/usr/bin/env python3
"""Sliced bit-serial MAX circuits for n=2,3 from SAT-minimal slice cells (first / mid / last), verified.
Slice = one bit position: state (dead flags / 3-state code) + the n key bits at that position -> max bit + next state.
n=2: best injective 2-bit code over all 24 (from slice2.py, per basis); n=3: natural dead flags.
usage: assemble.py -> sliced_cells.json (cells) and sliced.json (sizes, verified circuits)"""
import json, sys
from cellsat import synth_min, check
from constructions import verify

def specs(n, code):
    if n == 2:
        EQ, A, B = 0, 1, 2; sb = 2; states = [EQ, A, B]
        def nxt(st, k):
            if st == EQ: return (k[0] | k[1], EQ if k[0] == k[1] else (A if k[0] else B))
            return (k[0], A) if st == A else (k[1], B)
        cd = lambda st: code[st]
    else:
        sb = n; states = [d for d in range(1 << n) if d != (1 << n) - 1]
        def nxt(d, k):
            m = int(any(k[i] and not (d >> i) & 1 for i in range(n)))
            return (m, d | sum((m & (1 - k[i])) << i for i in range(n)))
        cd = lambda d: d
    mid, first, last = {}, {}, {}
    for st in states:
        for kk in range(1 << n):
            k = [(kk >> i) & 1 for i in range(n)]; m, ns = nxt(st, k)
            nc = cd(ns); c = cd(st)
            mid[c | (kk << sb)] = [m] + [(nc >> b) & 1 for b in range(sb)]
            last[c | (kk << sb)] = [m]
            if st == states[0]: first[kk] = [m] + [(nc >> b) & 1 for b in range(sb)]
    return sb, first, mid, last

# proven UNSAT below these sizes (slicen.py logs sl_*.log): b2 n=3 mid >=10 (s=9 UNSAT 392 s), nand n=3 mid >=14 (13 UNSAT)
SMIN = {('b2', 3, 'mid'): 10, ('nand', 3, 'mid'): 14, ('nand', 2, 'mid'): 7}

def cells(basis, n, code):
    sb, first, mid, last = specs(n, code)
    out = {}
    for name, sp, N0, no in (('first', first, n, sb+1), ('mid', mid, n+sb, sb+1), ('last', last, n+sb, 1)):
        r = synth_min(basis, N0, sp, no, smax=40, smin=SMIN.get((basis, n, name), 0))
        out[name] = {'size': r[0], 'gates': r[1][0], 'outputs': r[1][1], 'N0': N0}
        print(basis, n, name, r[0], flush=True)
    return sb, out

def assemble(basis, n, w, sb, cl):
    N = n*w; g = []
    def embed(c, ins):
        mp = list(ins)
        for a, b, op in c['gates']:
            g.append([mp[a], mp[b], op]); mp.append(N + len(g) - 1)
        return [mp[o] for o in c['outputs']]
    st = None; outs = []
    for j in range(w):
        keys = [i*w + j for i in range(n)]
        if w == 1: raise ValueError
        if j == 0: r = embed(cl['first'], keys)
        elif j == w-1: r = embed(cl['last'], st + keys)
        else: r = embed(cl['mid'], st + keys)
        outs.append(r[0]); st = r[1:]
    return g, outs

if __name__ == '__main__':
    basis, n = sys.argv[1], int(sys.argv[2])
    s2 = json.load(open('slice2.json')); code = tuple(s2[basis][1]) if n == 2 else None
    sb, cl = cells(basis, n, code); res = {'cells': cl, 'circuits': []}
    for w in range(2, 9):
        g, outs = assemble(basis, n, w, sb, cl)
        assert verify(basis, n*w, g, outs, n, w), (basis, n, w)
        res['circuits'].append({'basis': basis, 'n': n, 'w': w, 'size': len(g), 'gates': g, 'outputs': outs})
        print(basis, n, w, len(g), flush=True)
    json.dump(res, open(f'sliced_{basis}_{n}.json', 'w'))
