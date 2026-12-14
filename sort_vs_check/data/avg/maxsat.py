# Best number of inputs handled correctly by a B2 circuit with s gates, one-bit keys.
# usage: maxsat.py sort|check|checkbal n s      (check: uniform count; checkbal: balanced weights)
import sys
from pysat.formula import WCNF, IDPool
from pysat.examples.rc2 import RC2
kind, n, s = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
R = 1 << n
pool = IDPool(); V = lambda *a: pool.id(a); W = WCNF()
xs = lambda r: [(r >> i) & 1 for i in range(n)]
def srt(r): b = xs(r); k = sum(b); return [int(i >= n - k) for i in range(n)]
issorted = lambda r: xs(r) == srt(r)
nodes = n + s
val = lambda r, k: V('v', r, k)
for r in range(R):
    for i, b in enumerate(xs(r)): W.append([val(r, i) if b else -val(r, i)])
for g in range(s):
    k = n + g
    pairs = [(a, b) for a in range(k) for b in range(a + 1, k)] if k >= 2 else [(0, 0)]
    sel = [V('s', k, a, b) for a, b in pairs]
    W.append(sel)
    for i in range(len(sel)):
        for j in range(i + 1, len(sel)): W.append([-sel[i], -sel[j]])
    for (a, b), sv in zip(pairs, sel):
        for r in range(R):
            for va in range(2):
                for vb in range(2):
                    o = V('op', k, va, vb)
                    lits = [-sv, val(r, a) if va == 0 else -val(r, a), val(r, b) if vb == 0 else -val(r, b)]
                    W.append(lits + [-o, val(r, k)]); W.append(lits + [o, -val(r, k)])
nout = n if kind == 'sort' else 1
for j in range(nout):
    osel = [V('o', j, k) for k in range(nodes)]
    W.append(osel)
    for i in range(len(osel)):
        for i2 in range(i + 1, len(osel)): W.append([-osel[i], -osel[i2]])
for r in range(R):
    c = V('c', r)
    tg = srt(r) if kind == 'sort' else [int(issorted(r))]
    for j in range(nout):
        for k in range(nodes):
            W.append([-c, -V('o', j, k), val(r, k) if tg[j] else -val(r, k)])
    if kind == 'checkbal':
        ns = n + 1
        wgt = (R - ns) if issorted(r) else ns
    else: wgt = 1
    W.append([c], weight=wgt)
with RC2(W) as rc:
    m = rc.compute()
    cost = rc.cost
tot = R if kind != 'checkbal' else 2 * (n + 1) * (R - n - 1)
good = tot - cost
print(kind, n, s, 'best', good, '/', tot, flush=True)
