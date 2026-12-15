"""EIGHT numerics 1: for every available n=3 sorter family (wp 2,3) compute the FULL menu kills (Z, EQx, EQv, D, Dn) via layermenu/lm.py.
Reports per family: N, best menu kill (max over items), argmax, max over Z, top-layer (j=0) max, per-layer max over Z, min over menu.
usage: python3 eight_menu.py [files] > eight_menu.out"""
import sys, os, json, glob
import numpy as np
import c33, lm, kf
ctxs = {}
def run(path):
    c = c33.load(path)
    if c is None or c.get('n') != 3 or c.get('w') not in (2, 3) or not c.get('outputs'): return None
    wp = c['w']
    if wp not in ctxs: ctxs[wp] = lm.Ctx(3, wp)
    cx = ctxs[wp]
    cols = kf.evaluate(c)
    if not kf.sort_ok(c, cols): return None
    r = cx.report(c, check=False)
    top = max(k for k, it in zip(r['ks'], cx.items) if it['type'] == 'Z' and it['j'] == 0)
    perlayer = {j: max(k for k, it in zip(r['ks'], cx.items) if it['type'] == 'Z' and it['j'] == j) for j in range(wp)}
    return dict(wp=wp, N=r['N'], best=r['mmax'], arg=r['marg'], zmax=r['zmax'], top=top, perlayer=perlayer, mmin=r['mmin'], nitems=r['nitems'])
def files():
    fs = list(c33.fam_files())
    fs += sorted(glob.glob(os.path.join(c33.HERE, 'circuits', '*.json')))
    fs += [os.path.join(c33.HERE, f'machine_sort_3_{w}.json') for w in (2, 3)]
    return fs
if __name__ == '__main__':
    fs = sys.argv[1:] or files(); rows = []
    for f in fs:
        try: r = run(f)
        except Exception as e: print(f, 'ERR', repr(e)); continue
        if r is None: continue
        rel = os.path.relpath(f, os.path.join(c33.HERE, '..'))
        rows.append((r['wp'], r['best'], rel, r))
        print(f"{rel:48s} wp={r['wp']} N={r['N']:5d} best={r['best']:4d} [{r['arg']}] zmax={r['zmax']:4d} top={r['top']:4d} perlayer={r['perlayer']} minitem={r['mmin']}")
    for wp in (2, 3):
        rr = [x for x in rows if x[0] == wp]
        if rr: m = min(rr, key=lambda x: x[1]); print(f'MIN best-kill over {len(rr)} families at wp={wp}: {m[1]}  ({m[2]})')
