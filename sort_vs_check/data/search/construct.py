#!/usr/bin/env python3
"""Hand constructions (upper bounds only). Emits JSON lines compatible with verify.py / gen_lean.py."""
import json
AND=[0,0,0,1]; OR=[0,1,1,1]; XOR=[0,1,1,0]; LE=[1,1,0,1]   # LE: !a || b
class B:
    def __init__(s, kind, n, w): s.kind, s.n, s.w, s.N, s.g = kind, n, w, n*w, []
    def gate(s, a, b, tt): s.g.append([a, b, tt]); return s.N + len(s.g) - 1
    def le(s, a, b):
        """a,b lists of wires MSB first; returns wire for val(a) <= val(b); 4w-3 gates"""
        r = s.gate(a[-1], b[-1], LE)
        for j in range(len(a)-2, -1, -1):
            d = s.gate(a[j], b[j], XOR); t = s.gate(r, b[j], XOR); u = s.gate(d, t, AND); r = s.gate(r, u, XOR)
        return r
    def out(s, outs, note):
        return json.dumps({'result': 'CONSTRUCTED', 'note': note, 'circuit': {'kind': s.kind, 'n': s.n, 'w': s.w,
                'size': len(s.g), 'gates': s.g, 'outputs': outs}})
def key(i, w): return [i*w + j for j in range(w)]
res = []
b = B('check', 2, 3); res.append(b.out([b.le(key(0,3), key(1,3))], 'ripple comparator'))
b = B('check', 3, 2); r1 = b.le(key(0,2), key(1,2)); r2 = b.le(key(1,2), key(2,2)); res.append(b.out([b.gate(r1, r2, AND)], 'two ripple comparators + AND'))
# SORT(5,1): 9-comparator sorting network
b = B('sort', 5, 1); v = list(range(5))
for (i, j) in [(0,1),(3,4),(2,4),(2,3),(1,4),(0,3),(0,2),(1,3),(1,2)]:
    lo = b.gate(v[i], v[j], AND); hi = b.gate(v[i], v[j], OR); v[i], v[j] = lo, hi
res.append(b.out(v, '9-comparator sorting network, AND/OR per comparator'))
# SORT(3,2): 3 copies of the SAT-optimal 9-gate SORT(2,2)
S22 = [[0, 2, OR], [1, 3, XOR], [0, 4, XOR], [1, 6, [0,0,1,0]], [2, 6, [0,0,1,0]], [0, 8, XOR], [3, 9, [0,0,1,0]], [7, 10, OR], [5, 11, XOR]]
S22o = [8, 12, 4, 11]
def box(b, A, Bk):
    m = {0: A[0], 1: A[1], 2: Bk[0], 3: Bk[1]}
    for idx, (x, y, tt) in enumerate(S22): m[4+idx] = b.gate(m[x], m[y], tt)
    return [m[S22o[0]], m[S22o[1]]], [m[S22o[2]], m[S22o[3]]]
b = B('sort', 3, 2); K = [key(i,2) for i in range(3)]
K[0], K[1] = box(b, K[0], K[1]); K[1], K[2] = box(b, K[1], K[2]); K[0], K[1] = box(b, K[0], K[1])
res.append(b.out(K[0]+K[1]+K[2], '3-comparator network of optimal SORT(2,2) boxes'))
# SORT(2,3): MSB by AND/OR, ripple a<=b sharing XORs, then conditional swap of lower bits
b = B('sort', 2, 3); a = key(0,3); c = key(1,3)
r = b.gate(a[2], c[2], LE); ds = {}
for j in (1, 0):
    ds[j] = b.gate(a[j], c[j], XOR); t = b.gate(r, c[j], XOR); u = b.gate(ds[j], t, AND); r = b.gate(r, u, XOR)
ds[2] = b.gate(a[2], c[2], XOR)
mn = [b.gate(a[0], c[0], AND)]; mx = [b.gate(a[0], c[0], OR)]
for j in (1, 2):
    e = b.gate(ds[j], r, [0,0,1,0])          # d & !le  : swap needed
    mn.append(b.gate(a[j], e, XOR)); mx.append(b.gate(c[j], e, XOR))
res.append(b.out(mn+mx, 'ripple comparator + conditional swap'))
# SORT(5,1) via two full adders: count = s2 + 2(c1+c2); thresholds decoded directly
b = B('sort', 5, 1)
def fa(b, x, y, z):
    t = b.gate(x, y, XOR); s = b.gate(t, z, XOR); u = b.gate(x, y, AND); v = b.gate(t, z, AND); return s, b.gate(u, v, OR)
s1, c1 = fa(b, 0, 1, 2); s2, c2 = fa(b, s1, 3, 4)
T4 = b.gate(c1, c2, AND); T2 = b.gate(c1, c2, OR); T1 = b.gate(s2, T2, OR); T5 = b.gate(s2, T4, AND)
m = b.gate(s2, T2, AND); T3 = b.gate(m, T4, OR)
res.append(b.out([T5, T4, T3, T2, T1], 'two full adders + threshold decoding'))
open('constructed.jsonl', 'w').write('\n'.join(res) + '\n')
