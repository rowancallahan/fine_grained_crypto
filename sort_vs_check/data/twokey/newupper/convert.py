"""convert.py hit.json out.json : class family -> real gate list (one gate per class, polarity fixed for outputs, dead gates dropped)"""
import sys, json
fam = json.load(open(sys.argv[1])); n, w = fam['n'], fam['w']; V = n * w; R = 1 << V; FULL = (1 << R) - 1
INP = []
for v in range(V):
    t = 0
    for r in range(R):
        if (r >> (V - 1 - v)) & 1: t |= 1 << r
    INP.append(t)
def gt(op, A, B):
    o = 0
    for k, (p, q) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
        if op[k]: o |= (A if p else FULL ^ A) & (B if q else FULL ^ B)
    return o
T = list(INP); G = fam['gates']
for op, a, b in G: T.append(gt(op, T[a], T[b]))
outs = fam['outputs']
# stored polarity per class: outputs force it
lit = {}
for v in range(V): lit[INP[v]] = (v, 0); lit[FULL ^ INP[v]] = (v, 1)
lit[0] = ('c', 0); lit[FULL] = ('c', 1)
cls = {}; order = []
for gi, t in enumerate(T[V:]):
    if t in lit: continue
    k = min(t, FULL ^ t)
    if k not in cls: cls[k] = len(order); order.append(gi + V)   # rep original wire
pol = {}   # class key -> stored value
for k in cls: pol[k] = k
for o in outs:
    t = T[o]
    if t in lit: continue
    k = min(t, FULL ^ t)
    assert pol[k] in (k, t) ; pol[k] = t
# new wire for each class; operands resolved
newg = []; ref = {}   # orig wire -> (kind, idx, neg)
def resolve(wi):
    t = T[wi]
    if t in lit:
        v, neg = lit[t]; return ('c', None, neg) if v == 'c' else ('w', v, neg)
    k = min(t, FULL ^ t); return ('w', V + cls[k], int(t != pol[k]))
for k, i in sorted(cls.items(), key=lambda x: x[1]):
    wi = order[i]; op, a, b = G[wi - V]; ra, rb = resolve(a), resolve(b)
    # target stored value: pol[k]; orig value T[wi] ; flip if differ
    flip = int(T[wi] != pol[k])
    def val(r, x): return (x ^ r[2])           # operand value given stored bit x
    # operands as (index or None)
    ia = None if ra[0] == 'c' else ra[1]; ib = None if rb[0] == 'c' else rb[1]
    if ia is None and ib is None: raise SystemExit('const gate')
    if ia is None: ia = ib
    if ib is None: ib = ia
    tab = []
    for x in (0, 1):
        for y in (0, 1):
            va = (ra[2] if ra[0] == 'c' else x ^ ra[2]); vb = (rb[2] if rb[0] == 'c' else y ^ rb[2])
            if ra[0] != 'c' and rb[0] != 'c' and ia == ib and x != y: tab.append(None); continue
            if ra[0] == 'c' and rb[0] != 'c': vb = y ^ rb[2]
            if rb[0] == 'c' and ra[0] != 'c': va = x ^ ra[2]
            tab.append(op[2 * va + vb] ^ flip)
    if ia == ib:   # same wire both operands (or const): only x==y entries matter
        if ra[0] == 'c': tab = [tab[0], tab[1], tab[0], tab[1]]  # depends on y only -> but ia=ib so x=y; recompute below
    newg.append([tab, ia, ib])
# simpler robust recompute for degenerate cases: define table by enumerating the stored bits of distinct operands
for g, (k, i) in zip(newg, sorted(cls.items(), key=lambda x: x[1])):
    wi = order[i]; op, a, b = G[wi - V]; ra, rb = resolve(a), resolve(b); flip = int(T[wi] != pol[k])
    tab = []
    for x in (0, 1):
        for y in (0, 1):
            if g[1] == g[2] and x != y: tab.append(0); continue   # unreachable entry
            va = ra[2] if ra[0] == 'c' else (x ^ ra[2]); vb = rb[2] if rb[0] == 'c' else (y ^ rb[2])
            if ra[0] == 'c' and rb[0] == 'w': vb = (y ^ rb[2])
            tab.append(op[2 * va + vb] ^ flip)
    g[0] = tab
# dead gate removal; outputs
orefs = [resolve(o) for o in outs]
for r in orefs: assert r[2] == 0 and r[0] == 'w', ('output needs inversion/const', r)
orefs = [r[1] for r in orefs]
live = set(); st = [x for x in orefs if x >= V]
while st:
    x = st.pop()
    if x in live: continue
    live.add(x); st += [y for y in newg[x - V][1:] if y >= V]
keep = sorted(live); idx = {x: V + i for i, x in enumerate(keep)}
mp = lambda x: idx.get(x, x)
final = [[newg[x - V][0], mp(newg[x - V][1]), mp(newg[x - V][2])] for x in keep]
res = {'n': n, 'w': w, 'inputs': V, 'gates': final, 'outputs': [mp(x) for x in orefs], 'classes': len(cls), 'size': len(final),
       'note': 'wire i*w+j = bit j (0=MSB) of key i; op table index 2*a+b; outputs i*w+j = bit j of i-th smallest key'}
json.dump(res, open(sys.argv[2], 'w'))
print('classes', len(cls), 'gates', len(final))
