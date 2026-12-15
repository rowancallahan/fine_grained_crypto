"""Families 1,2: natural sorters (all comparator networks of minimal size and +1, 4 comparator styles, rank sort) and random redundant variants.
usage: python3 run_natural.py  -> run_natural.out ; best circuits saved to best_<n>_<wp>.json"""
import sys, os, json, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lm, kf
CELLS = [(3, 2), (3, 3), (4, 2), (4, 3)]
SIZES = {3: (3, 4), 4: (5, 6)}
def line(n, wp, name, r): return f"({n},{wp}) {name:34s} N={r['N']:4d} Zmax={r['zmax']:3d} [{r['zarg']}] menu_max={r['mmax']:3d} [{r['marg']}] types={r['bytype']}"
for n, wp in CELLS:
    ctx = lm.Ctx(n, wp); print(f'== ({n},{wp}) items={len(ctx.items)} 4(n-1)={4*(n-1)}', flush=True)
    results = []
    nets = []
    for sz in SIZES[n]:
        ns = lm.all_networks(n, sz); print(f' size {sz}: {len(ns)} sorting networks', flush=True)
        if sz > min(SIZES[n]) and len(ns) > 600: random.Random(0).shuffle(ns); ns = ns[:600]
        nets += ns
    for net in nets:
        for st in ('xor', 'mux', 'pxor', 'pmux'):
            c = lm.network_circuit(n, wp, net, st); r = ctx.report(c)
            results.append((r['mmax'], r['zmax'], f'net{list(net)}/{st}', r, c))
    for st in ('ripple', 'prefix'):
        c = lm.rank_circuit(n, wp, st); r = ctx.report(c); results.append((r['mmax'], r['zmax'], f'rank-{st}', r, c))
    results.sort(key=lambda x: (x[0], x[1]))
    bystyle = {}
    for m, z, name, r, c in results:
        key = name.split('/')[-1] if name.startswith('net') else name
        bystyle.setdefault(key, (m, z, name, r, c))
    for key, (m, z, name, r, c) in bystyle.items(): print(' best of style', line(n, wp, name[:34], r), flush=True)
    zbest = min(results, key=lambda x: (x[1], x[0]))
    print(' best by Z-only:', line(n, wp, zbest[2][:34], zbest[3]))
    print(' worst:', line(n, wp, results[-1][2][:34], results[-1][3]))
    best = results[0]; print(' BEST menu:', line(n, wp, best[2], best[3]), flush=True)
    json.dump(best[4], open(f'best_{n}_{wp}.json', 'w'))
    json.dump(zbest[4], open(f'bestZ_{n}_{wp}.json', 'w'))
    # family 2: random non-minimal variants of the best natural circuit
    for extra in (2, 5, 10):
        mm = []; zz = []
        for seed in range(15):
            c = lm.add_redundant(best[4], extra, random.Random(seed)); r = ctx.report(c); mm.append(r['mmax']); zz.append(r['zmax'])
        print(f' random +{extra} redundant gates on best (15 seeds): menu_max min/med/max = {min(mm)}/{sorted(mm)[7]}/{max(mm)} Zmax min = {min(zz)}  (base {best[0]}/{best[1]})', flush=True)
    for extra in (3, 8):
        mm = []
        for seed in range(15):
            c0 = lm.network_circuit(n, wp, kf.NETS[n], 'xor'); c = lm.add_redundant(c0, extra, random.Random(100 + seed)); mm.append(ctx.report(c)['mmax'])
        print(f' random +{extra} on standard xor network (15 seeds): menu_max min/max = {min(mm)}/{max(mm)}', flush=True)
