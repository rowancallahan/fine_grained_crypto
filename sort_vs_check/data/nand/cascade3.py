#!/usr/bin/env python3
"""Structural vs semantic constants under MSB-column := 0.
Structural propagation (three-valued on gates, NAND(0,*)=1, NAND(1,1)=0, else unknown, also NAND(a,a)=NOT a when a const)
vs semantic constant (truth table). Reports distinct non-atom functions that die as constants:
 rd  = direct readers of a column input,  fw = forward-propagated structural constants,
 bk  = forced backward (input of a structural/semantic const-0 gate, itself not yet const structurally),
 sem = semantic-only constants (reconvergence)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cascade import *
def run(n, w, gates, outs):
    N = n*w; ins, full = tts(N); cs = {i*w for i in range(n)}
    v0 = list(ins)
    for a, b in gates: v0.append(full ^ (v0[a] & v0[b]))
    v1 = list(ins)
    for p in cs: v1[p] = 0
    for a, b in gates: v1.append(full ^ (v1[a] & v1[b]))
    st = {p: 0 for p in cs}          # structural value 0/1, absent = unknown
    kind = {}
    for gi, (a, b) in enumerate(gates):
        x = N+gi; sa, sb = st.get(a), st.get(b)
        if sa == 0 or sb == 0: st[x] = 1; kind[x] = 'rd' if (a in cs or b in cs) else 'fw'
        elif sa == 1 and sb == 1: st[x] = 0; kind[x] = 'fw'
    # backward: inputs of const-0 (semantic) gates
    sem0 = {N+gi for gi in range(len(gates)) if v1[N+gi] == 0}
    bk = set()
    for gi, (a, b) in enumerate(gates):
        if N+gi in sem0:
            for u in (a, b):
                if u >= N and u not in st: bk.add(u)
    atoms0 = {0, full} | set(ins)
    seen = {}
    cnt = dict(colonly=0, rd=0, fw=0, bk=0, sem=0, other=0)
    z = [sum(1 << x for x in range(1 << N) if not (x >> p) & 1) for p in range(N)]
    sup = lambda f: frozenset(p for p in range(N) if ((f >> (1 << p)) ^ f) & z[p])
    for gi in range(len(gates)):
        x = N+gi; f = v0[x]
        if f in atoms0 or f in seen: continue
        seen[f] = 1
        if v1[x] not in (0, full): cnt['other'] += 1; continue
        if sup(f) <= cs: cnt['colonly'] += 1
        elif x in kind: cnt[kind[x]] += 1
        elif x in bk: cnt['bk'] += 1
        else: cnt['sem'] += 1
    return len(seen), cnt
if __name__ == '__main__':
    base = os.path.dirname(os.path.abspath(__file__)); seen = set()
    for name, n, w, g, o in all_circuits(base):
        if n*w > 12 or n < 3 or w < 2 or not verify(n, w, g, o): continue
        key = (n, w, tuple(g), tuple(o))
        if key in seen: continue
        seen.add(key); M, c = run(n, w, g, o)
        print('%-45s n=%d w=%d M=%3d %s' % (name[-45:], n, w, M, c))
