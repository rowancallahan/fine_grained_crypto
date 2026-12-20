import sys
from an import *
import numpy as np
from scipy.optimize import linprog
CLE = {0: 0, 1: 1, 2: 5, 3: 9, 4: 13}
name, w = sys.argv[1], int(sys.argv[2])
n, outs, res, st = load(name)
r = len(res[0][1]); print('==', name, 'families', len(res), 'size', r, 'status', st)
fams = [f for _, f, _ in res]
# ---- kill tables per level and assignment
def killtab(f):
    T = {}
    for l in range(w):
        for ca in (0, 1):
            for cb in (0, 1):
                rf, m = residual_family(f, n, {2 * l: ca, 2 * l + 1: cb})
                T[(l, ca, cb)] = r - len(rf)
    return T
tabs = [killtab(f) for f in fams]
def resC(l, ca, cb):  # complexity of residual function
    return CLE[w - 1] if ca == cb or l == w - 1 else CLE[l]
# best tie restriction
best = Counter(max(T[k] for k in T if resC(*k) == CLE[w - 1]) for T in tabs)
print('best kill to LE_{w-1} (const restrictions):', sorted(best.items()))
for l in range(w):
    print(' level', l, 'tie00', sorted(Counter(T[(l, 0, 0)] for T in tabs).items()), 'tie11', sorted(Counter(T[(l, 1, 1)] for T in tabs).items()),
          '01', sorted(Counter(T[(l, 0, 1)] for T in tabs).items()), '10', sorted(Counter(T[(l, 1, 0)] for T in tabs).items()))
# ---- idea 7: averages
for l in range(w):
    avg = [sum(T[(l, a, b)] for a in (0, 1) for b in (0, 1)) / 4 for T in tabs]
    # implied bound: r >= avg_l(kill + C(res))
    imp = [sum(T[(l, a, b)] + resC(l, a, b) for a in (0, 1) for b in (0, 1)) / 4 for T in tabs]
    print(' idea7 level', l, 'avg kill min/max', min(avg), max(avg), ' implied bound avg(kill+C(res)) min', min(imp), 'needs', CLE[w])
alltie = [sum(T[(l, c, c)] for l in range(w) for c in (0, 1)) / (2 * w) for T in tabs]
print(' idea7 avg over all ties: min', min(alltie), 'max', max(alltie))
# minimax: fixed distribution lam over restrictions maximizing min_F sum lam*(kill+C(res))
keys = sorted(tabs[0].keys())
A = np.array([[-(T[k] + resC(*k)) for k in keys] + [1.0] for T in tabs])
c = np.zeros(len(keys) + 1); c[-1] = -1
lp = linprog(c, A_ub=A, b_ub=np.zeros(len(tabs)), A_eq=[[1.0] * len(keys) + [0.0]], b_eq=[1.0], bounds=[(0, 1)] * len(keys) + [(None, None)])
print(' idea7 minimax fixed-distribution bound:', round(lp.x[-1], 4), 'needs', CLE[w], ' lam:', {k: round(v, 3) for k, v in zip(keys, lp.x) if v > 1e-6})
# pure strategy: min_F max_rho
print(' pure: min_F max_rho (kill+C(res)) =', min(max(T[k] + resC(*k) for k in keys) for T in tabs))
# ---- idea 6: level supports
iv = invars(n)
def levs(t):
    s = support(t, n); return sorted(set(i // 2 for i in s))
Dl = Counter(); Tl = Counter(); Ml = Counter(); tot = Counter(); mass = Counter()
for f in fams:
    L = [levs(t) for t in f]
    d = Counter(max(x) for x in L); tp = Counter(min(x) for x in L); mm = Counter(l for x in L for l in x)
    Dl[tuple(d[l] for l in range(w))] += 1; Tl[tuple(tp[l] for l in range(w))] += 1; Ml[tuple(mm[l] for l in range(w))] += 1
    tot[sum(len(x) for x in L)] += 1
    ms = [0.0] * w
    for x in L:
        for l in x: ms[l] += 1 / len(x)
    mass[tuple(round(v, 2) for v in ms)] += 1
print(' idea6 deepest-level partition (#gates whose deepest level is l), l=0..:', sorted(Dl.items()))
print(' idea6 shallowest-level partition:', sorted(Tl.items()))
print(' idea6 #gates sensitive to level l:', sorted(Ml.items()))
print(' idea6 total sum of #levels:', sorted(tot.items()))
print(' idea6 fractional mass per level: min per level', [min(k[l] for k in mass) for l in range(w)], 'distinct profiles', len(mass))
# ---- idea 5: two-level union (w>=3)
if w >= 3:
    def killset(f, fix):
        """gates (tts) that are trivial or duplicate of a smaller-indexed (by canonical order) class under fix. order-free: #killed = r - classes"""
        rf, m = restrict_fam(sorted(f), n, fix)
        ivs = set(invars(m)); seen = set(); K = set()
        # use a topological order: sort by... approximate with given sorted order; killed set as multiset of dup groups
        groups = {}
        for t, x in zip(sorted(f), rf):
            x = norm(x, m)
            if x == 0 or x in ivs: K.add(t)
            else: groups.setdefault(x, []).append(t)
        return K, groups
    stat = Counter()
    for f in fams:
        bestpair = None
        for cA in (0, 1):
            for cB in (0, 1):
                A = {0: cA, 1: cA}; B = {2 * (w - 1): cB, 2 * (w - 1) + 1: cB}
                kA = r - len(residual_family(f, n, A)[0]); kB = r - len(residual_family(f, n, B)[0])
                AB = dict(A); AB.update(B); kAB = r - len(residual_family(f, n, AB)[0])
                KA, gA = killset(f, A); KB, gB = killset(f, B)
                # union lower bound: trivially-dead under A or B, plus merges
                # merge-graph union: union-find over gates merged by A or by B, plus trivial ones
                par = {t: t for t in f}
                def fd(x):
                    while par[x] != x: x = par[x]
                    return x
                for g in list(gA.values()) + list(gB.values()):
                    for t in g[1:]: par[fd(t)] = fd(g[0])
                comps = {}
                for t in f: comps.setdefault(fd(t), []).append(t)
                triv = KA | KB
                alive = sum(1 for cmp in comps.values() if not any(t in triv for t in cmp))
                union = r - alive
                key = (kA, kB, union, kAB)
                if bestpair is None or key[3] > bestpair[3] or (key[3] == bestpair[3] and key > bestpair): bestpair = key
        stat[bestpair] += 1
    print(' idea5 (killA_top, killB_bottom, union bound, kill under both) best over constants:', sorted(stat.items()))
    print(' idea5 need kill under both >=', 8, '; residual LE_%d costs %d so max possible is %d' % (w - 2, CLE[w - 2], r - CLE[w - 2]))
# ---- idea 8c: wire substitution x := h (h = literal or gate or complement, independent of x), residual must be LE_{w-1} or LT_{w-1}
R_ = 1 << n; ONE = (1 << R_) - 1
def tgt(l, strict):
    t = 0
    for rr in range(R_):
        a = b = 0
        for l2 in range(w):
            if l2 == l: continue
            a = 2 * a + ((rr >> (2 * l2)) & 1); b = 2 * b + ((rr >> (2 * l2 + 1)) & 1)
        if (a < b) if strict else (a <= b): t |= 1 << rr
    return t
TG = {l: (tgt(l, False), tgt(l, True)) for l in range(w)}
o = outs[0]
sub = Counter(); subonly = Counter(); ex = None
for f, T in zip(fams, tabs):
    bc = max(T[k] for k in T if resC(*k) == CLE[w - 1])
    bs = 0; bwhat = None
    for x in range(n):
        l = x // 2
        cands = [(iv[i], 'in%d' % i) for i in range(n) if i != x] + [(t, 'gate') for t in f if x not in support(t, n)]
        for h, nm in cands:
            for neg in (0, 1):
                hh = h ^ ONE if neg else h
                D = ~(iv[x] ^ hh) & ONE
                if ((o ^ TG[l][0]) & D) and ((o ^ TG[l][1]) & D): continue
                k = r - len(classes(f, D, n, free=[i for i in range(n) if i != x]))
                if k > bs: bs = k; bwhat = (x, nm, neg)
    sub[(bc, bs)] += 1
print(' idea8c (best const kill, best wire-substitution kill):', sorted(sub.items()))
