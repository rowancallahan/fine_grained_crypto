"""For every family and Z(j,c): |C| (classes constant on {layer j = c}), |R| (direct readers), |C u R|, |C u R u L| (L = literal-image classes),
kill, and kill - |C u R| ; plus 'closed' count D*: closure of C u R under 'has a member gate with an input in a class of C or a layer-j variable'.
All sets die (Lemma 1/1')."""
import sys, os, json, glob
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import kf, lm
from classify import fams

def run(c):
    n, wp = c['n'], c['w']; V = n * wp; cols = kf.evaluate(c)
    if c['outputs'] and not kf.sort_ok(c, cols): return None
    G = np.stack(cols[V:]); norm = lm._norm_rows(G)
    triv0 = {np.packbits(np.zeros(G.shape[1], np.uint8)).tobytes()} | {r.tobytes() for r in lm._norm_rows(np.stack(cols[:V]))}
    keys = []; cls = {}; cid = {}
    for t, r in enumerate(norm):
        k = r.tobytes()
        if k in triv0: continue
        if k not in cls: cls[k] = []; keys.append(k)
        cls[k].append(t); cid[V + t] = len(keys) - 1
    N = len(keys); ctx = lm.Ctx(n, wp); res = []
    zero = np.packbits(np.zeros(1, np.uint8))
    for it, (idx, trv) in zip(ctx.items, ctx.pre):
        if it['type'] != 'Z': continue
        j = it['j']; img = {}; Cc = set(); Lc = set()
        for ci, k in enumerate(keys):
            row = lm._norm_rows(G[cls[k][0]:cls[k][0] + 1][:, idx])[0]
            rk = row.tobytes(); img.setdefault(rk, []).append(ci)
            if not row.any(): Cc.add(ci)
            elif rk in trv: Lc.add(ci)
        Rr = set()
        for ci, k in enumerate(keys):
            for t in cls[k]:
                if any(0 <= x < V and x % wp == j for x in c['gates'][t][1:]): Rr.add(ci)
        D = set(Cc) | Rr; ch = True
        while ch:
            ch = False
            for ci, k in enumerate(keys):
                if ci in D: continue
                for t in cls[k]:
                    if any(x >= V and cid.get(x) in Cc for x in c['gates'][t][1:]): D.add(ci); ch = True; break
        kill = N - len({r for r in img if r not in trv})
        res.append(dict(name=it['name'], kill=kill, C=len(Cc), R=len(Rr), CR=len(Cc | Rr), CRL=len(Cc | Rr | Lc), D=len(D | Lc), L=len(Lc)))
    return N, res

if __name__ == '__main__':
    files = sys.argv[1:] or fams()
    for f in files:
        try: c = json.load(open(f))
        except Exception: continue
        if not isinstance(c, dict) or 'n' not in c or 'gates' not in c or c['n'] * c['w'] > 12: continue
        c = dict(c, gates=[(tuple(g[0]), g[1], g[2]) for g in c['gates']])
        r = run(c)
        if r is None: continue
        N, res = r; n = c['n']
        mx = max(res, key=lambda x: x['kill'])
        print(f"{os.path.relpath(f, HERE):34s} n={n} wp={c['w']} N={N:4d} 2n+1={2*n+1} min over items: kill={min(x['kill'] for x in res):4d} |C|={min(x['C'] for x in res):3d} |R|={min(x['R'] for x in res):3d} |CuR|={min(x['CR'] for x in res):3d} |CuRuL|={min(x['CRL'] for x in res):3d} | kill-|CuRuL| min={min(x['kill']-x['CRL'] for x in res)}")
