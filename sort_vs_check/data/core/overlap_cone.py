"""Cone-based order/move sharing per bit level (extends jobs_share.py, same definitions).
For every index set I of k wires (k = 3, or 5 at w = 2): shared(I) = O(I) & M(I). Reports min/max shared
over all index sets, and, for the index set of minimum |O|, classifies each shared gate by its support
(over ALL inputs): 'pairxor j' = exactly a_j xor b_j for two keys (up to complement); else the set of
bit levels j touched. usage: overlap_cone.py K CIRCUIT.json"""
import sys, itertools, collections
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from positions import load, cone
K=int(sys.argv[1]); path=sys.argv[2]
n, W, gates, outs = load(path); N = n*W
# full truth tables over all 2^N inputs (for support/classification)
R = 1 << N
cols = [[(r >> (N-1-p)) & 1 for r in range(R)] for p in range(N)]
for a, b, f in gates: cols.append([f[2*cols[a][r]+cols[b][r]] for r in range(R)])
def nz(c): return tuple(c) if c[0] == 0 else tuple(1-x for x in c)
def support(c):
    s = []
    for p in range(N):
        bit = 1 << (N-1-p)
        if any(c[r] != c[r ^ bit] for r in range(R)): s.append(p)
    return s
pairxor = {}
for i, i2 in itertools.combinations(range(n), 2):
    for j in range(W):
        pairxor[nz([cols[i*W+j][r] ^ cols[i2*W+j][r] for r in range(R)])] = f'x{j}({i}{i2})'
# distinct-key rows and index-set machinery (as jobs_share.py)
rows = [xs for xs in itertools.product(range(1 << W), repeat=3) if len(set(xs)) == 3]
perm = [tuple(sorted(range(3), key=lambda i: xs[i])) for xs in rows]
def rix(xs): return int(''.join(format(x, f'0{W}b') for x in xs), 2)
cn = cone(N, gates, outs)
perms = sorted(set(perm))
idx = {p: [rix(rows[t]) for t in range(len(rows)) if perm[t] == p] for p in perms}
cmask = {}
for g in cn:
    a, b, _ = gates[g-N]; mk = 1 << g
    for q in (a, b):
        if q >= N: mk |= cmask[q]
    cmask[g] = mk
def Mset(I):
    seen = 0; st = [o for o in outs if o >= N]; Is = set(I)
    while st:
        x = st.pop()
        if x < N or (seen >> x) & 1 or x in Is: continue
        seen |= 1 << x; a, b, _ = gates[x-N]; st += [a, b]
    return seen
def valid(I):
    seen = {}
    for p in perms:
        for r in idx[p]:
            key = tuple(cols[g][r] for g in I)
            if seen.setdefault(key, p) != p: return False
    return True
pc = lambda x: bin(x).count('1')
res = []
for I in itertools.combinations(cn, K):
    if valid(I):
        O = 0
        for g in I: O |= cmask[g]
        M = Mset(I); res.append((pc(O), pc(O & M), O, M, I))
print(f"{path.split('/')[-1]} w={W} |T|={len(cn)} k={K} index sets={len(res)}")
if not res: sys.exit()
sh = [t[1] for t in res]
print(f"  shared over index sets: min {min(sh)} max {max(sh)}")
for lab, t in (('min |O|', min(res, key=lambda t: (t[0], t[1]))), ('least shared', min(res, key=lambda t: (t[1], t[0])))):
    O, M = t[2], t[3]; S = [g for g in cn if (O >> g) & 1 and (M >> g) & 1]
    cls = collections.Counter()
    for g in S:
        c = nz(cols[g])
        if c in pairxor: cls['pairxor level ' + pairxor[c][1]] += 1
        else:
            lv = tuple(sorted({p % W for p in support(cols[g])}))
            cls['levels ' + ''.join(map(str, lv))] += 1
    print(f"  {lab}: |O|={t[0]} shared={t[1]} I={t[4]}")
    for k_, v in sorted(cls.items()): print(f"     {k_}: {v}")
