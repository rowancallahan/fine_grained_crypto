#!/usr/bin/env python3
"""Explicit NAND-only constructions for general (n,w), built as gate lists and verified exhaustively.
 checker_chain: per adjacent pair a ripple comparator (LSB first), cell maj(~a,b,z) in 5 NANDs
   [g=NAND(b,z); h=NAND(a,g); i=NAND(b,h); j=NAND(z,h); z'=NAND(i,j)], first cell (z=1) in 2 NANDs; pair cost 5w-3;
   then AND of the n-1 flags, 2 NANDs per extra flag (NAND, then NOT).  Total (n-1)(5w-3)+2(n-2).
 sorter_network: comparators from a sorting network; each = ripple comparator (5w-3) + MSB AND/OR (5) ... or swap cells.
   2-sorter cost: (5w-3) + 6 per bit (swap cell, 6 NANDs: min,max from s=le,a,b) -> 11w-3 (generic) and 11w-4 with
   a 5-gate MSB cell (AND/OR) - see sorter2()."""
import itertools, sys, json
from nandsat import targets

class C:
    def __init__(s, N): s.N = N; s.g = []
    def nand(s, a, b): s.g.append([min(a,b), max(a,b)]); return s.N + len(s.g) - 1
    def inv(s, a): return s.nand(a, a)

def le_ripple(c, A, B):
    """A,B lists of wire ids, MSB first. returns wire = [val(A) <= val(B)]."""
    w = len(A); z = None
    for j in range(w-1, -1, -1):
        a, b = A[j], B[j]
        if z is None:
            g = c.nand(a, b); z = c.nand(a, g)          # = ~a | b
        else:
            g = c.nand(b, z); h = c.nand(a, g); i = c.nand(b, h); jj = c.nand(z, h); z = c.nand(i, jj)
    return z

def and_wires(c, ws):
    cur = ws[0]
    for k, x in enumerate(ws[1:]):
        t = c.nand(cur, x)
        cur = c.inv(t)
    return cur

def checker_chain(n, w):
    c = C(n*w); keys = [[i*w+j for j in range(w)] for i in range(n)]
    fl = [le_ripple(c, keys[i], keys[i+1]) for i in range(n-1)]
    return c, [and_wires(c, fl)]

def swap_cell(c, s, a, b):
    # min,max given s=[a<=b]; 6 NANDs (found by SAT, cell2.py)
    g0 = c.nand(s, a); g1 = c.nand(s, b); g2 = c.nand(a, g0); g3 = c.nand(b, g1); g4 = c.nand(g1, g2)
    g5 = c.nand(g0, g3)
    # verify semantic in tests: outputs (mn,mx)
    return g5, g4

def sorter2(c, A, B):
    """returns (minkey, maxkey) wire lists (MSB first)."""
    w = len(A)
    if w == 1:   # 5-NAND 1-bit comparator (optimal by SAT): min = AND, max = OR
        g = c.nand(A[0], B[0]); mn = c.inv(g)
        mx = c.nand(c.inv(A[0]), c.inv(B[0]))
        return [mn], [mx]
    s = le_ripple(c, A, B)
    mn, mx = [], []
    for j in range(w):
        # MSB: plain AND/OR would also work but swap cell is generic
        m, M = swap_cell(c, s, A[j], B[j]); mn.append(m); mx.append(M)
    return mn, mx

NETS = {2:[(0,1)], 3:[(0,1),(1,2),(0,1)], 4:[(0,1),(2,3),(0,2),(1,3),(1,2)],
        5:[(0,1),(3,4),(2,4),(2,3),(0,3),(0,2),(1,4),(1,3),(1,2)]}
def sorter_net(n, w):
    c = C(n*w); keys = [[i*w+j for j in range(w)] for i in range(n)]
    for (i,j) in NETS[n]:
        keys[i], keys[j] = sorter2(c, keys[i], keys[j])
    return c, [x for k in keys for x in k]

def verify(kind, n, w, c, outs):
    N = n*w; T = targets(kind, n, w)
    for x in range(1<<N):
        v = [(x>>p)&1 for p in range(N)]
        for a,b in c.g: v.append(1-(v[a]&v[b]))
        for h,o in enumerate(outs):
            if v[o] != T[h][x]: return False
    return True

if __name__ == '__main__':
    rows = []
    for n in range(2,7):
        for w in range(1,5):
            if n*w > 14: continue
            c,o = checker_chain(n,w)
            ok = verify('check',n,w,c,o)
            formula = (n-1)*(5*w-3)+2*(n-2)
            rows.append(('check',n,w,len(c.g),formula,ok))
    for n in range(2,6):
        for w in range(1,5):
            if n*w > 14: continue
            c,o = sorter_net(n,w)
            ok = verify('sort',n,w,c,o)
            rows.append(('sort',n,w,len(c.g),len(NETS[n])*(11*w-3 if w>1 else 5),ok))
    for r in rows: print(*r)
    json.dump(rows, open('constructions.json','w'))
