#!/usr/bin/env python3
"""Cause breakdown of dying members under MSB-column := 0, and distribution of column-only members by support size.
usage: cascade2.py  (selected circuits)"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cascade import *
def causes(n, w, gates, outs):
    N = n*w; ins, full = tts(N); colpos = [i*w for i in range(n)]; cs = set(colpos)
    v0 = list(ins)
    for a, b in gates: v0.append(full ^ (v0[a] & v0[b]))
    ov = {p: 0 for p in colpos}
    v1 = list(ins)
    for p in colpos: v1[p] = 0
    for a, b in gates: v1.append(full ^ (v1[a] & v1[b]))
    T = 1 << N
    z = [sum(1 << x for x in range(T) if not (x >> p) & 1) for p in range(N)]
    sup = lambda f: frozenset(p for p in range(N) if ((f >> (1 << p)) ^ f) & z[p])
    atoms0 = {0, full} | set(ins); atoms1 = {0, full} | {ins[p] for p in range(N) if p not in cs}
    rep = {}
    for gi in range(len(gates)):
        f = v0[N+gi]
        if f in atoms0: continue
        rep.setdefault(f, []).append(gi)
    res = dict(colonly=0, direct=0, cascade=0, litcollapse=0, merge=0)
    bysize = {}
    img = {}
    for f, gis in rep.items():
        g = v1[N+gis[0]]; S = sup(f)
        if S <= cs:
            res['colonly'] += 1; bysize[len(S)] = bysize.get(len(S), 0) + 1; continue
        if g in (0, full):
            direct = any(a in cs or b in cs for gi in gis for (a, b) in [gates[gi]])
            res['direct' if direct else 'cascade'] += 1
        elif g in atoms1: res['litcollapse'] += 1
        else: img[g] = img.get(g, 0) + 1
    res['merge'] = sum(c-1 for c in img.values())
    res['total'] = sum(res[k] for k in ('colonly','direct','cascade','litcollapse','merge'))
    return len(rep), res, dict(sorted(bysize.items()))
if __name__ == '__main__':
    base = os.path.dirname(os.path.abspath(__file__)); seen = set()
    for name, n, w, g, o in all_circuits(base):
        if n*w > 12 or n < 3 or w < 2 or not verify(n, w, g, o): continue
        key = (n, w, tuple(g), tuple(o))
        if key in seen: continue
        seen.add(key); M, r, bs = causes(n, w, g, o)
        print('%-45s n=%d w=%d M=%3d %s colonly-by-support-size=%s 5(n-1)+1=%d' % (name[-45:], n, w, M, r, bs, 5*(n-1)+1))
