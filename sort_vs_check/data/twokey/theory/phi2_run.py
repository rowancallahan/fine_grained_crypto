"""phi2_run: all measures of phi2_meas on the 273 families of phi_run.fams, with per-layer drops (best c / min c).
usage: python3 phi2_run.py [K8dir] ; output JSON to $PHI2_JSON (default /tmp/phi2_run.json) and a per-n summary."""
import sys, os, json
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import phi_lib as P, phi_run, phi2_meas as M
KEYS = ('N', 'Phi', 'Ncos', 'D', 'Q1', 'Q2', 'Q3')
res = []
for nm, d in phi_run.fams():
    try:
        c = P.norm_circ(d) if not isinstance(d['gates'][0][2], tuple) else d
        if not P.sort_ok(c): continue
        n, w = c['n'], c['w']
        b = M.circ_measures(c)
        lay = {k: [] for k in KEYS}
        for j in range(w):
            ds = {k: [] for k in KEYS}
            for cc in (0, 1):
                im = M.circ_measures(c, {v: cc for v in P.layer(c, j)}, drop_layer=j)
                for k in KEYS: ds[k].append(b[k] - im[k])
            for k in KEYS: lay[k].append(max(ds[k]))
        res.append(dict(name=nm, n=n, w=w, base={k: b[k] for k in KEYS + ('Nlin', 'r1', 'r2')}, lay=lay))
    except Exception as e: print('ERR', nm, repr(e))
json.dump(res, open(os.environ.get('PHI2_JSON', '/tmp/phi2_run.json'), 'w'))
g = defaultdict(list)
for r in res: g[r['n']].append(r)
print('per n: for each measure: [min over (circuit,layer) of best-c drop | min over circuits of max-layer drop | natural-xor per-layer drop (n,w=3 or max w)] ; violations mu>N ; circuits with drop<n')
for n in sorted(g):
    rs = g[n]; nat = [r for r in rs if r['name'].startswith('nat_xor')]
    nr = max(nat, key=lambda r: r['w']) if nat else None
    line = f"n={n} #{len(rs)}"
    for k in KEYS:
        mn = min(min(r['lay'][k]) for r in rs); mxl = min(max(r['lay'][k]) for r in rs)
        nd = nr['lay'][k] if nr else None
        viol = sum(r['base'][k] > r['base']['N'] for r in rs); lown = sum(min(r['lay'][k]) < n for r in rs)
        line += f" | {k}: {mn},{mxl},nat{nd},viol{viol},<n:{lown}"
    print(line)
