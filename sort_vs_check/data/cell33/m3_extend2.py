"""Multi-pad extensions of isoadv_3_3: add k random xor-pad classes, keep when M<=3 (kills only grow); write those with M==3.
usage: m3_extend2.py src out_prefix count seed"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from m3lib import *
src, outp, count, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]); rnd = random.Random(seed)
C, ctx = load(src); made = 0; tries = 0
while made < count and tries < count * 40:
    tries += 1; D = C; k = rnd.choice([1, 2, 3, 4, 6])
    for _ in range(k):
        T = tables(D, ctx); wires = list(range(ctx.V)) + D['order']
        for _ in range(200):
            a, p = rnd.choice(wires), rnd.choice(wires)
            if a == p: continue
            E = add_xor_pad(D, ctx, a, p, T)
            if E is None: continue
            E = prune(E); S = members(E, ctx); N0, kk = kills(ctx, S)
            if max(kk.values()) <= 3: D = E; break
    T = tables(D, ctx); S = members(D, ctx, T); N0, kk = kills(ctx, S)
    if max(kk.values()) == 3 and is_sort(D, ctx, T) and sl_ok(D, ctx):
        to_json(D, ctx, f'{outp}_{seed}_{made}.json'); made += 1
        print(made, 'N', N0, 'gates', len(D['order']), 'kills', [kk[(i, c)] for i in range(3) for c in (0, 1)], flush=True)
