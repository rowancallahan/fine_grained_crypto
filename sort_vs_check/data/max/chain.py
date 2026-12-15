#!/usr/bin/env python3
"""Chain of n-1 bit-serial max-of-two cells (SAT-minimal slices from sliced_{basis}_2.json) and the elimination / Sergeev constructions.
Verified; prints sizes and the key-fix kill (key := 0^w) of each construction.  writes chain.json."""
import json, sys
from constructions import verify, build as cbuild
from kills import kill

def chain(basis, n, w, cells):
    N = n*w; g = []
    def embed(c, ins):
        mp = list(ins)
        for a, b, op in c['gates']:
            g.append([mp[a], mp[b], op]); mp.append(N + len(g) - 1)
        return [mp[o] for o in c['outputs']]
    cur = list(range(w))            # key 0 wires (MSB first)
    for i in range(1, n):
        A, B = cur, [i*w + j for j in range(w)]; st = None; out = []
        for j in range(w):
            if w == 1: out.append(None); break
            if j == 0: r = embed(cells['first'], [A[j], B[j]])
            elif j == w-1: r = embed(cells['last'], st + [A[j], B[j]])
            else: r = embed(cells['mid'], st + [A[j], B[j]])
            out.append(r[0]); st = r[1:]
        cur = out
    return g, cur

if __name__ == '__main__':
    res = []
    cells = {b: json.load(open(f'sliced_{b}_2.json'))['cells'] for b in ('b2', 'nand')}
    for basis in ('b2', 'nand'):
        for n in range(2, 7):
            for w in range(2, 7):
                g, outs = chain(basis, n, w, cells[basis])
                assert verify(basis, n*w, g, outs, n, w), (basis, n, w)
                ks = [kill(basis, n, w, g, outs, i) for i in range(n)] if n*w <= 14 else None
                res.append({'kind': 'chain', 'basis': basis, 'n': n, 'w': w, 'size': len(g), 'kill_by_key': ks, 'gates': g, 'outputs': outs})
                print(basis, 'chain', n, w, len(g), ks, flush=True)
    json.dump(res, open('chain.json', 'w'))
