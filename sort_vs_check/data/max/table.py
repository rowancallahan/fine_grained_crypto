#!/usr/bin/env python3
"""Compile intervals [L,U] for MAX(n,w) from results.jsonl (SAT) + constructions (all re-verified here); writes circuits.json (best circuit per cell/basis) and table.json."""
import json, glob
from constructions import verify
L = {}; U = {}; best = {}
def upd_U(basis, n, w, size, gates, outs, src):
    k = (basis, n, w)
    if k not in U or size < U[k]:
        assert verify(basis, n*w, gates, outs, n, w), (k, src)
        U[k] = size; best[k] = {'basis': basis, 'n': n, 'w': w, 'size': size, 'source': src, 'gates': gates, 'outputs': outs}
for l in open('results.jsonl'):
    r = json.loads(l); k = (r['basis'], r['n'], r['w'])
    if r['result'] == 'UNSAT': L[k] = max(L.get(k, 0), r['s'] + 1)
    elif r['result'] == 'SAT': c = r['circuit']; upd_U(*k, r['s'], c['gates'], c['outputs'], 'sat')
for src, f in (('constructions', 'constructions.json'), ('chain', 'chain.json')):
    for c in json.load(open(f)):
        if c['w'] >= 1 and c.get('verified', True): upd_U(c['basis'], c['n'], c['w'], c['size'], c['gates'], c['outputs'], src + ':' + c.get('kind', ''))
for f in glob.glob('sliced_*.json'):
    for c in json.load(open(f))['circuits']: upd_U(c['basis'], c['n'], c['w'], c['size'], c['gates'], c['outputs'], 'slice')
cells = [(2,1),(3,1),(4,1),(5,1),(6,1),(2,2),(3,2),(4,2),(2,3),(2,4),(3,3),(2,5)]
tab = {}
for b in ('b2', 'nand'):
    for n, w in cells:
        k = (b, n, w); lo = L.get(k, n*w - 1 if True else 0); u = U.get(k)
        tab[f'{b}_{n}_{w}'] = {'L': lo, 'U': u}
        print(b, n, w, 'L', lo, 'U', u, '' if lo == u else '[gap]')
json.dump(tab, open('table.json', 'w'), indent=0)
json.dump(list(best.values()), open('circuits.json', 'w'))
