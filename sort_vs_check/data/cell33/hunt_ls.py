"""Hunt B: class-level local search (layermenu/localsearch.py) minimising max-kill over a CHOSEN item subset.
usage: python3 hunt_ls.py n wp start.json seconds seed spec   spec in: Z00 (only Z0=0) | Z01 | top (Z0=0,Z0=1) | bot | mid | Zall | all | top_bot
The returned circuit is rebuilt and re-verified from scratch with the FULL menu (exact sorter + all Z kills)."""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'layermenu')); sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import lm
orig = lm.make_items
spec = sys.argv[6]
def sel(items, wp):
    out = []
    for it in items:
        if it['type'] != 'Z' and spec not in ('all',): continue
        j = it['j']; c = int(it['name'].split('=')[1]) if it['type'] == 'Z' else None
        ok = {'Z00': j == 0 and c == 0, 'Z01': j == 0 and c == 1, 'top': j == 0, 'bot': j == wp - 1, 'mid': 0 < j < wp - 1,
              'Zall': True, 'all': True, 'top_bot': j in (0, wp - 1)}[spec]
        if ok: out.append(it)
    return out
def patched(n, wp, neg=True, check=True): return sel(orig(n, wp, neg, check), wp)
lm.make_items = patched
import localsearch
n, wp = int(sys.argv[1]), int(sys.argv[2]); start = sys.argv[3]; secs = float(sys.argv[4]); seed = int(sys.argv[5])
F, best, snap, ctx, cols0 = localsearch.run(n, wp, start, secs, seed, log=lambda s: None)
print(f'spec={spec} start={os.path.basename(start)} seed={seed}: best max-kill over subset = {best[0]} (items {[it["name"] for it in ctx.items]})')
if snap is not None:
    lm.make_items = orig
    full = lm.Ctx(n, wp); r = full.report(snap)
    zk = {it['name']: k for it, k in zip(full.items, r['ks']) if it['type'] == 'Z'}
    print('   VERIFIED (exact sorter, full menu): N', r['N'], 'Z kills', zk, 'menu max', r['mmax'])
    json.dump(snap, open(os.path.join(HERE, f'hls_{n}_{wp}_{spec}_s{seed}.json'), 'w'))
