"""Exclusive alive counts and charging. For a base assignment, A_i = alive gates for key i (others at base).
E_i = A_i minus union of A_j (j != i). charge_i = sum over g in A_i of 1/#{j : g in A_j}."""
import json, math, random
from perkey import alive, fams
def bases(n, w, seed=0):
    rng = random.Random(seed); M = (1 << w) - 1
    out = {'spread': [(m * M) // (n - 1) for m in range(n)],
           'clustered': [min(M, m) for m in range(n)],
           'reversed_spread': [((n - 1 - m) * M) // (n - 1) for m in range(n)]}
    for s in range(2):
        out[f'random{s}'] = [rng.randrange(M + 1) for _ in range(n)]
    return out
rows = []
for n in (4, 8, 16, 32):
    L = int(math.log2(n))
    for w in sorted({L, 2 * L}):
        if n * w > 160: continue
        for name, c in fams(n, w).items():
            best = None
            for bname, base in bases(n, w).items():
                As = [alive(c, n, w, i, base) for i in range(n)]
                cnt = {}
                for A in As:
                    for g in A: cnt[g] = cnt.get(g, 0) + 1
                E = [sum(1 for g in A if cnt[g] == 1) for A in As]
                ch = [sum(1.0 / cnt[g] for g in A) for A in As]
                rec = dict(base=bname, excl_sum_per_nwl=round(sum(E) / (n * w * L), 3),
                           excl_sum_per_size=round(sum(E) / c.size, 3),
                           charge_min_per_wl=round(min(ch) / (w * L), 3))
                if best is None:
                    best = {k: (v, bname) for k, v in rec.items() if k != 'base'}
                else:
                    for k, v in rec.items():
                        if k != 'base' and v < best[k][0]: best[k] = (v, bname)
            r = dict(n=n, w=w, family=name, size=c.size, **{k: v for k, v in best.items()})
            rows.append(r); print(json.dumps(r), flush=True)
json.dump(rows, open('perkey2.json', 'w'), indent=0)
