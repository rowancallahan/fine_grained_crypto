"""blockzero (top-layer masked) families on the full layer menu, with per-layer breakdown."""
import sys, os, glob
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'twokey'))
import lm, func_n
files = sorted(glob.glob(os.path.join(HERE, 'bzfam', 'sorter_*.json'))) + [os.path.join(HERE, '..', 'blockzero', 'sorter_4_3_1.json')]
for f in files:
    c = func_n.bz_to_kf(f); ctx = lm.Ctx(c['n'], c['w']); r = ctx.report(c)
    perlayer = {}
    for k, it in zip(r['ks'], ctx.items):
        d = perlayer.setdefault(it['j'], {}); d[it['type']] = max(d.get(it['type'], 0), k)
        if it['type'] == 'Z': d[it['name']] = k
    print(os.path.basename(f), f"(n,w')=({c['n']},{c['w']}) N={r['N']} Zmax={r['zmax']} menu_max={r['mmax']} [{r['marg']}] menu_min={r['mmin']}")
    for j, d in sorted(perlayer.items()): print('   layer', j, d)
