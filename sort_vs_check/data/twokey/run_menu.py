"""Task 1+2: verify menu items leave a sorter; kills of every item on minimal (2,2) circuits and constructions."""
from tk import *
import collections, sys
def summarize(c, label, items, out):
    cols = eval_circ(c); assert sort_ok(c, cols)
    N0 = N_of(cols, 2 * c['w'])
    res = run_menu(c, items, cols)
    bad = [(n, v) for n, k, v in res if not (v[0] and v[1])]
    bytype = collections.defaultdict(int)
    for (n, k, v), it in zip(res, items): bytype[it['type'] if 'type' in it else 'x'] = max(bytype[it['type'] if 'type' in it else 'x'], k)
    mx = max(k for n, k, v in res); mn = min(k for n, k, v in res)
    arg = [n for n, k, v in res if k == mx][:4]
    out.append((label, len(c['gates']), N0, mn, mx, dict(bytype), arg, bad))
    return res
if __name__ == '__main__':
    out = []
    circs = load_json_circs(os.path.join(HERE, '..', 'experiments', 'circs_2_2_9.json'))
    items2 = menu(2)
    print('menu(2) size', len(items2), [i['name'] for i in items2])
    allbad = 0; hist = collections.Counter(); histmin = collections.Counter(); per = collections.Counter()
    for ci, c in enumerate(circs):
        res = summarize(c, f'min22_{ci}', items2, out)
        allbad += len(out[-1][-1]); hist[out[-1][4]] += 1; histmin[out[-1][3]] += 1
    print('min (2,2) circuits:', len(circs), 'items failing sorter verify:', allbad)
    print(' N0 distribution:', collections.Counter(o[2] for o in out))
    print(' max kill over menu histogram:', sorted(hist.items()), ' min-kill histogram', sorted(histmin.items()))
    # per-type table over the 165 circuits: min over circuits of max-over-items of that type
    typ = collections.defaultdict(list)
    for o in out: 
        for t, k in o[5].items(): typ[t].append(k)
    for t, l in typ.items(): print(' type', t, 'max-kill over circuits: min', min(l), 'max', max(l), collections.Counter(l))
    for w in (2, 3, 4, 5):
        for name, c in [('ripple_xor', ripple(w, 0)), ('ripple_mux', ripple(w, 1)), ('prefix', prefix_sorter(w))]:
            o = []
            items = menu(w); summarize(c, f'{name}_w{w}', items, o)
            r = o[0]; print(f'{r[0]}: gates={r[1]} N={r[2]} min-kill={r[3]} max-kill={r[4]} bytype={r[5]} argmax={r[6]} verifyfail={len(r[7])}')
    rng = random.Random(1)
    for w in (2, 3, 4):
        for variant in (0, 1):
            for ex in (3, 8):
                for s in range(3):
                    c = ripple(w, variant, random.Random(s), ex)
                    o = []; summarize(c, 'rand', menu(w), o); r = o[0]
                    print(f'rand ripple v{variant} w={w} extra={ex} seed={s}: gates={r[1]} N={r[2]} min={r[3]} max={r[4]} bytype={r[5]}')
