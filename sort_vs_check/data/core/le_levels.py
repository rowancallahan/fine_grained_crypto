"""Optimal LE_W circuits (W=3: 6 inputs, a_j = var j, b_j = var W+j, j=0 top) by SAT enumeration with
family blocking, and their level counts.
Level counting (as level_overlap.py): level k = 0 (bottom bit, j = W-1) .. W-1 (top bit);
a class is counted at level k if, after zeroing all bits below level k, it is nontrivial and depends on
level k.  Reports per family: counted per level (M_k = distinct images), private per level, multi-level
classes, overlap = sum (m-1)^+.
usage: python3 le_levels.py W s max_families time_limit_s
"""
import sys, time, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc
W, s, MAXF, TL = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
NI = 2 * W; PTS = 1 << NI; MASK = (1 << PTS) - 1
def bit(x, i): return (x >> i) & 1
inp = [sum(bit(x, i) << x for x in range(PTS)) for i in range(NI)]
def val(x, off): return sum(bit(x, off + j) << (W - 1 - j) for j in range(W))
LE = sum((1 if val(x, 0) <= val(x, W) else 0) << x for x in range(PTS))
def norm(t): return t ^ MASK if t & 1 else t
TRIV = {0} | {norm(i) for i in inp}
cnt = [0]
def var():
    cnt[0] += 1; return cnt[0]
cl = []
g = [[var() for _ in range(PTS)] for _ in range(s)]
op = [[var() for _ in range(4)] for _ in range(s)]
sel = []
for k in range(s):
    opts = [('x', i) for i in range(NI)] + [('g', j) for j in range(k)]
    sk = []
    for slot in range(2):
        d = {o: var() for o in opts}
        enc = CardEnc.equals(lits=list(d.values()), bound=1, top_id=cnt[0]); cl += enc.clauses; cnt[0] = max(cnt[0], enc.nv)
        sk.append(d)
    for i0, o0 in enumerate(opts):
        for i1, o1 in enumerate(opts):
            if i1 <= i0: cl.append([-sk[0][o0], -sk[1][o1]])
    sel.append(sk)
    t = op[k]; cl.append([-t[0]])
    for a0, a1, b0, b1 in ((0, 2, 1, 3), (0, 1, 2, 3)):
        x1, x2 = var(), var(); cl.append([x1, x2])
        cl += [[-x1, t[a0], t[a1]], [-x1, -t[a0], -t[a1]], [-x2, t[b0], t[b1]], [-x2, -t[b0], -t[b1]]]
    iv = [[var() for _ in range(PTS)] for _ in range(2)]
    for slot in range(2):
        for o, v in sk[slot].items():
            for p in range(PTS):
                a = iv[slot][p]
                if o[0] == 'x': cl.append([-v, a if bit(inp[o[1]], p) else -a])
                else:
                    b = g[o[1]][p]; cl += [[-v, -a, b], [-v, a, -b]]
    for p in range(PTS):
        a, b, y = iv[0][p], iv[1][p], g[k][p]
        for va in (0, 1):
            for vb in (0, 1):
                tv = op[k][2 * va + vb]; la = -a if va else a; lb = -b if vb else b
                cl += [[la, lb, -tv, y], [la, lb, tv, -y]]
# output: last gate = LE up to complement
neg = var()
for p in range(PTS):
    want = bit(LE, p)
    cl += [[neg, g[s - 1][p] if want else -g[s - 1][p]], [-neg, -g[s - 1][p] if want else g[s - 1][p]]]
for k in range(s - 1):
    cl.append([sel[j][sl][('g', k)] for j in range(k + 1, s) for sl in range(2)])
for j in range(s):
    for k in range(j + 1, s):
        d = [var() for _ in range(PTS)]
        for p in range(PTS):
            cl += [[-d[p], g[j][p], g[k][p]], [-d[p], -g[j][p], -g[k][p]]]
        cl.append(d)
S = Solver(name='cadical153', bootstrap_with=cl)
def lvl_bits(k): return [kk * W + (W - 1 - k) for kk in range(2)]
def zero_below(f, k):
    low = sum(1 << b for kk in range(k) for b in lvl_bits(kk)); out = 0
    for x in range(PTS): out |= bit(f, x & ~low) << x
    return out
def dep(f, bits): return any(bit(f, x) != bit(f, x ^ (1 << l)) for l in bits for x in range(PTS))
def levels(fam):
    cls = sorted({norm(f) for f in fam if norm(f) not in TRIV})
    m = {f: [] for f in cls}; M = []
    for k in range(W):
        imgs = set()
        for f in cls:
            h = norm(zero_below(f, k))
            if h in TRIV: continue
            if dep(h, lvl_bits(k)): imgs.add(h); m[f].append(k)
        M.append(len(imgs))
    priv = [sum(1 for f in cls if m[f] == [k]) for k in range(W)]
    counted = [sum(1 for f in cls if k in m[f]) for k in range(W)]
    multi = sum(1 for f in cls if len(m[f]) >= 2)
    ov = sum(max(len(m[f]) - 1, 0) for f in cls)
    lowc = tuple(sum(1 for f in cls if m[f] and min(m[f]) == k) for k in range(W))
    highc = tuple(sum(1 for f in cls if m[f] and max(m[f]) == k) for k in range(W))
    none = sum(1 for f in cls if not m[f])
    return len(cls), tuple(M), tuple(counted), tuple(priv), multi, ov, lowc, highc, none
from collections import Counter
hist = Counter(); t0 = time.time(); nf = 0
while nf < MAXF and time.time() - t0 < TL:
    if not S.solve(): print("exhausted", flush=True); break
    mdl = set(l for l in S.get_model() if l > 0)
    fam = [sum(1 << p for p in range(PTS) if g[k][p] in mdl) for k in range(s)]
    nf += 1
    hist[levels(fam)] += 1
    for k in range(s):
        ink = var()
        if k == 0: ins = []
        ins.append(ink)
        for f in fam:
            S.add_clause([ink] + [(-g[k][p] if bit(f, p) else g[k][p]) for p in range(PTS)])
    S.add_clause([-x for x in ins])
print(f"W={W} s={s} families={nf} time={time.time()-t0:.0f}s")
print("count  (N, M_k bottom..top, counted per level, private per level, multi, overlap, charged-to-lowest-level, charged-to-highest-level, counted-nowhere)")
for k, v in hist.most_common(): print(v, k)
