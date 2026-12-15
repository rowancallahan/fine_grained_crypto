"""Re-verify every anneal_*.json (exhaustive sorting check, recomputed drops) and write best_n_w.json + table."""
import glob, json, sys; sys.path.insert(0, '.')
from keystep_lib import *
best = {}; rows = []
for f in sorted(glob.glob('keystep_adv/anneal_*.json')):
    r = json.load(open(f)); n, w = r['n'], r['w']
    ok, M0, dr = report(n, w, r['gate_list'], r['outputs'])
    assert ok, f
    md = max(dr.values()); rows.append((n, w, f.split('/')[-1], len(r['gate_list']), M0, md, min(dr.values())))
    if (n, w) not in best or md < best[n, w][0]:
        best[n, w] = (md, M0, {'n': n, 'w': w, 'M': M0, 'maxdrop': md, 'drops': {f'{k},{c}': v for (k, c), v in dr.items()},
                              'gates': r['gate_list'], 'outputs': r['outputs'], 'source': f.split('/')[-1]})
for (n, w), (md, M0, d) in best.items(): json.dump(d, open(f'keystep_adv/best_{n}_{w}.json', 'w'))
print('cell | run | gates | M | max drop | min drop')
for r in rows: print(*r, sep=' | ')
print(); print('cell | best max drop | M | 6w | 5w-1')
for (n, w), (md, M0, d) in sorted(best.items()): print(f'({n},{w}) | {md} | {M0} | {6*w} | {5*w-1}')
