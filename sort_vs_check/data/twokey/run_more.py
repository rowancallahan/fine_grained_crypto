"""Task 4 (single-variable fixings of the 165 minimal (2,2) circuits), 2-layer peels, w=2 Z-only exact SAT summary helper."""
from tk import *
import collections
circs = load_json_circs(os.path.join(HERE, '..', 'experiments', 'circs_2_2_9.json'))
print('== Task 4: single-variable fixings, 165 minimal (2,2) circuits (N0=9 for all)')
tab = collections.defaultdict(collections.Counter)
for c in circs:
    cols = eval_circ(c)
    for v in range(4):
        for cc in (0, 1):
            N0, N1 = counts(c, cols, {v: ('c', cc)})
            tab[(v, cc)][(N0 - N1, N1)] += 1
names = ['a0', 'a1', 'b0', 'b1']
for (v, cc), cnt in sorted(tab.items()):
    print(f'  {names[v]}:={cc}  (kills,N_residual):count  ', dict(sorted(cnt.items())))
print('  summary kills histogram over all fixings:', sorted(collections.Counter(k for cnt in tab.values() for (k, n1), m in cnt.items() for _ in range(m)).items()))
# per-circuit: min over fixings of kills, max
mins = collections.Counter(); maxs = collections.Counter()
for c in circs:
    cols = eval_circ(c); ks = [kills(c, cols, {v: ('c', cc)}) for v in range(4) for cc in (0, 1)]
    mins[min(ks)] += 1; maxs[max(ks)] += 1
print('  per-circuit min kills over the 8 fixings:', sorted(mins.items()), ' max:', sorted(maxs.items()))
# fixing a variable also identification of two variables (a_j:=b_j etc): kills
print('== identifications x_u := x_v for all ordered pairs (kills histogram over circuits)')
for u in range(4):
    for v in range(4):
        if u == v: continue
        h = collections.Counter(kills(c, eval_circ(c), {u: ('v', v, 0)}) for c in circs)
        print(f'  {names[u]}:={names[v]}', dict(sorted(h.items())))
print('== 2-layer peels (residual sort(2,w-2))')
for w in (3, 4, 5):
    base = ripple(w, 0); bc = eval_circ(base)
    items = [it for it in menu2(w) if all(residual_has_sorter(base, bc, it['rho'], it['kept']))]
    print(f' w={w}: menu2 items total {len(menu2(w))}, verified-valid {len(items)}')
    for name, c in [('ripple_xor', ripple(w, 0)), ('ripple_mux', ripple(w, 1)), ('prefix', prefix_sorter(w))]:
        cols = eval_circ(c); ks = [(kills(c, cols, it['rho']), it['name']) for it in items]
        mn = min(ks); mx = max(ks); N0 = N_of(cols, 2 * w)
        print(f'   {name}: gates={len(c["gates"])} N={N0} 2-layer kills min {mn} max {mx}; number with kills>=10: {sum(k>=10 for k,_ in ks)}/{len(ks)}; best layer-pair constant-only max {max(k for k,n in ks if "D" not in n)}')
