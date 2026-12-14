"""Worst slack of candidate inequalities over all COMPLETE (sorter-verified) families. usage: python3 ineq_table.py"""
import sys, os, json, glob
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import classify, cr_count

files = [f for f in classify.fams() if '/partial/' not in f] + sorted(glob.glob(os.path.join(HERE, '..', 'keyfix', 'opt_2_2.json'))) + sorted(glob.glob(os.path.join(HERE, 'sat', 'out', '*.json')))
rows = []
for f in files:
    try: c = json.load(open(f))
    except Exception: continue
    if not isinstance(c, dict) or 'n' not in c or 'gates' not in c or c['n'] * c['w'] > 12 or not c.get('outputs'): continue
    c = dict(c, gates=[(tuple(g[0]), g[1], g[2]) for g in c['gates']])
    try: r = classify.analyse(c)
    except AssertionError as e: print('assert', f, e); continue
    if r is None: continue
    q = classify.ineqs(r); n, wp = r['n'], r['wp']
    Z = q['Z']; kmin = min(min(z) for z in Z)
    cr = cr_count.run(c)[1]
    zc = {x['name']: x for x in cr}
    crmin = min(x['CR'] for x in cr); crL = min(x['CRL'] for x in cr)
    rows.append(dict(f=os.path.relpath(f, HERE), n=n, wp=wp, N=r['N'], maxZ=q['maxZ'], minZ=kmin, I1=q['I1'], I2=q['I2'],
                     I3=q['I3'], I5=q['I5'], ORmin=min(r['OR']), Rsum=sum(r['R']), CRmin=crmin, CRLmin=crL,
                     CRmax_over_layers=max(min(zc[f'Z{j}=0']['CR'], zc[f'Z{j}=1']['CR']) for j in range(wp)),
                     maxkill_minus_2n1=q['maxZ'] - (2 * n + 1), maxkill_minus_4n1=q['maxZ'] - 4 * (n - 1)))
def worst(key, by_n=True):
    out = {}
    for r in rows:
        k = (r['n'], r['wp'])
        if k not in out or r[key] < out[k][0]: out[k] = (r[key], r['f'])
    return out
print('families:', len(rows))
for key in ['I1', 'I2', 'I3', 'I5', 'maxkill_minus_2n1', 'maxkill_minus_4n1', 'ORmin', 'CRmin', 'CRLmin', 'Rsum']:
    print(key, {k: v for k, v in sorted(worst(key).items())})
json.dump(rows, open(os.path.join(HERE, 'ineq_table.json'), 'w'), indent=0)
