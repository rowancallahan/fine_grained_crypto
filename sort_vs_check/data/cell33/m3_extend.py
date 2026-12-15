"""(1a) From an M=2 family (isoadv_3_3), add one class a xor p via the live pad  o(a,.) -> o(h,.) , h = g xor p, g = a xor p.
S' = S + {a^p}; kill_j' = kill_j + 1 - eps_j (eps_j = 1 iff image of the new class is a NEW nontrivial class under fixing j).
Enumerate all (a,p), keep new classes with M' = 3, verify fully (sorter, SL, exact kills), write json."""
import sys, os, json, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from m3lib import *
src = sys.argv[1]; out = sys.argv[2]; limit = int(sys.argv[3]) if len(sys.argv) > 3 else 40
C, ctx = load(src); T = tables(C, ctx); S = members(C, ctx, T)
N0, k0 = kills(ctx, S); print('base N', N0, 'kills', k0, 'gates', len(C['order']))
fix = [(t, c) for t in ctx.tops for c in (0, 1)]
imgcls = [{ctx.norm(ctx.restrict(f, t, c)) for f in S if ctx.restrict(f, t, c) not in ctx.triv} for t, c in fix]
cls = {ctx.norm(f) for f in S if f not in ctx.triv}
wires = [v for v in range(ctx.V)] + C['order']
cands = {}; seen_new = 0
for a in wires:
    for p in wires:
        if p == a: continue
        f = T[a] ^ T[p]
        if f in ctx.triv or ctx.norm(f) in cls: continue
        key = ctx.norm(f)
        if key in cands: cands[key].append((a, p)); continue
        eps = []
        for j, (t, c) in enumerate(fix):
            im = ctx.restrict(f, t, c)
            eps.append(0 if im in ctx.triv or ctx.norm(im) in imgcls[j] else 1)
        cands[key] = [(a, p)] ; cands[key].append(eps) if False else None
        cands[key] = [(a, p)]
        cands.setdefault(('eps', key), eps)
good = [k for k in cands if not isinstance(k, tuple) and sum(cands[('eps', k)]) < 6]
print('distinct new classes a^p:', sum(1 for k in cands if not isinstance(k, tuple)), 'with some eps_j=0 (=> M becomes 3):', len(good))
res = []
random.seed(1); random.shuffle(good)
for k in good:
    eps = cands[('eps', k)]
    for (a, p) in cands[k][:6]:
        D = add_xor_pad(C, ctx, a, p, T)
        if D is None: continue
        D = prune(D); TT = tables(D, ctx); SS = members(D, ctx, TT); N1, kk = kills(ctx, SS)
        if max(kk.values()) == 3 and is_sort(D, ctx, TT) and sl_ok(D, ctx):
            res.append((D, N1, kk, eps, (a, p))); break
    if len(res) >= limit: break
print('verified M=3 families:', len(res))
for i, (D, N1, kk, eps, ap) in enumerate(res):
    to_json(D, ctx, f'{out}_{i}.json')
    if i < 10: print(i, 'N', N1, 'gates', len(D['order']), 'kills', [kk[(i2, c)] for i2 in range(3) for c in (0, 1)], 'eps', eps, 'pad', ap)
