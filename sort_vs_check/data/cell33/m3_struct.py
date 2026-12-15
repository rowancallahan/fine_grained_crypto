"""(3) which classes die under each single-top fixing in a family: classes with trivial image, and merge groups."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from m3lib import *
C, ctx = load(sys.argv[1]); T = tables(C, ctx); S = members(C, ctx, T); N0, k = kills(ctx, S)
print('N', N0, 'gates', len(C['order']))
outs = {T[o]: j for j, o in enumerate(C['outputs']) if o >= ctx.V}
pos = {T[x]: kk for kk, x in enumerate(C['order'])}
def name(f):
    deps = [v for v in range(ctx.V) if ctx.restrict(f, v, 0) != ctx.restrict(f, v, 1)]
    return f"gate#{pos[f]} outidx={outs.get(f)} support={len(deps)}vars"
for i, t in enumerate(ctx.tops):
    for c in (0, 1):
        groups = {}
        for f in S:
            if f in ctx.triv: continue
            im = ctx.restrict(f, t, c)
            groups.setdefault('TRIV' if im in ctx.triv else ctx.norm(im), []).append(f)
        print(f'top{i}:={c}  kill', k[(i, c)])
        for key, L in groups.items():
            if key == 'TRIV' or len({ctx.norm(f) for f in L}) > 1:
                print('   ', 'trivial image:' if key == 'TRIV' else 'merge:', [name(f) for f in L])
