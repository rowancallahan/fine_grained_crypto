import sys, itertools
from an import *
name, nk, w = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
n, outs, res, st = load(name)
r = len(res[0][1]); print('==', name, 'families', len(res), 'size', r, st)
R = 1 << n; ONE = (1 << R) - 1
def act(t, perm, dual):
    y = 0
    for rr in range(R):
        if (t >> rr) & 1:
            r2 = 0
            for i in range(n):
                if (rr >> i) & 1: r2 |= 1 << ((i // nk) * nk + perm[i % nk])
            if dual: r2 ^= R - 1
            y |= 1 << r2
    return norm(y, n)
G = [(p, d) for p in itertools.permutations(range(nk)) for d in (0, 1)]
fams = [f for _, f, _ in res]; famset = set(fams)
outn = set(norm(o, n) for o in outs)
orb = Counter(); stab = Counter(); symg = Counter(); permsym = Counter(); un = Counter(); closed = 0; dualfix = Counter()
allorbfun = Counter()
for f in fams:
    imgs = [frozenset(act(t, p, d) for t in f) for p, d in G]
    O = set(imgs); orb[len(O)] += 1
    closed += all(i in famset for i in O)
    stab[sum(1 for i in imgs if i == f)] += 1
    U = set().union(*O); un[len(U)] += 1
    ps = sum(1 for t in f if all(act(t, p, 0) == t for p, d in G))
    permsym[ps] += 1
    fs = sum(1 for t in f if all(act(t, p, d) == t for p, d in G)); symg[fs] += 1
    dualfix[sum(1 for t in f if act(t, tuple(range(nk)), 1) == t)] += 1
print(' group size', len(G), ' families closed under group:', closed, 'of', len(fams))
print(' orbit sizes:', sorted(orb.items()))
print(' stabiliser sizes:', sorted(stab.items()))
print(' size of union of gate functions over the orbit (one circuit has %d):' % r, sorted(un.items()))
print(' # gate fns invariant under all key permutations:', sorted(permsym.items()), ' (outputs:', len(outn), ')')
print(' # gate fns invariant under whole group:', sorted(symg.items()))
print(' # gate fns self-dual as classes:', sorted(dualfix.items()))
common = set(fams[0])
for f in fams: common &= f
print(' functions common to ALL families:', len(common), ' of which outputs', len(common & outn))
allf = Counter(t for f in fams for t in f)
print(' distinct functions over all families:', len(allf))
# non-output functions: how many distinct orbits of functions does a family touch
def forb(t): return frozenset(act(t, p, d) for p, d in G)
no = Counter()
for f in fams:
    orbs = set(forb(t) for t in f if t not in outn)
    no[(len([t for t in f if t not in outn]), len(orbs))] += 1
print(' (non-output gates, distinct function-orbits among them):', sorted(no.items()))
# single-key top peel: kill when top bit of key k := 0 / 1
kt = Counter()
for f in fams:
    ks = []
    for k in range(nk):
        ks.append(tuple(r - len(residual_family(f, n, {k: c})[0]) for c in (0, 1)))
    kt[tuple(sorted(ks))] += 1
print(' per-key top-bit kills ((kill at 0, kill at 1) per key, sorted over keys):', sorted(kt.items()))
