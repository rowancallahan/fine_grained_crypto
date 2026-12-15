"""n-key top layer Z(0,c): guaranteed kills (|R u X|), stage-wise kills of sequential top fixings, per family.  X = n top-bit output classes; R = readers of a top literal."""
import sys, os, json, glob, itertools, random, collections
S = '/tmp/claude-0/s/485910380405/scratchpad/k8dir/sort_vs_check/data'
sys.path.insert(0, S + '/layermenu'); sys.path.insert(0, S + '/keyfix'); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np, kf, lm
import func_n
def to_kf(d):
    d = dict(d); d['gates'] = [(tuple(op), a, b) for op, a, b in d['gates']]; return d
def analyse(c, perm_limit=24):
    n, wp = c['n'], c['w']; V = n * wp; cols = kf.evaluate(c)
    if not kf.sort_ok(c, cols): return None
    tops = [i * wp for i in range(n)]
    N0 = kf.nclasses(cols[V:], kf.trivset(cols[:V]))
    triv0 = kf.trivset(cols[:V])
    topn = {kf.norm(cols[t]) for t in tops}
    X = {kf.norm(cols[c['outputs'][i * wp]]) for i in range(n)} - triv0
    first = {}; R = set()
    for gi, (op, a, b) in enumerate(c['gates']):
        wi = V + gi; nn = kf.norm(cols[wi])
        if nn in triv0 or nn in first: continue
        first[nn] = wi
        ina = (a >= 0 and kf.norm(cols[a]) in topn); inb = (b >= 0 and kf.norm(cols[b]) in topn)
        if ina or inb: R.add(nn)
    out = {'n': n, 'wp': wp, 'N': N0, 'R': len(R), 'X': len(X), 'RX': len(R | X)}
    for cc in (0, 1):
        tot = kf.loss(c, cols, {t: cc for t in tops}); out[f'kill{cc}'] = tot[0] - tot[1]
        prof = []
        for perm in itertools.islice(itertools.permutations(tops), perm_limit):
            seq = []; prev = N0
            for k in range(1, n + 1):
                a0, a1 = kf.loss(c, cols, {t: cc for t in perm[:k]}); seq.append(prev - a1); prev = a1
            prof.append(seq)
        out[f'stage{cc}_min'] = [min(p[i] for p in prof) for i in range(n)]
        out[f'stage{cc}_firstmin'] = min(p[0] for p in prof)
    return out
fams = []
def add(lab, c):
    try: r = analyse(c)
    except Exception as e: print('skip', lab, repr(e)[:80]); return
    if r: r['label'] = lab; fams.append(r)
for (n, wp, size) in ((3, 2, 3), (3, 3, 3), (4, 2, 5), (4, 3, 5)):
    nets = lm.all_networks(n, size)[:2]
    for net in nets:
        for st in ('xor', 'mux', 'pxor'):
            add(f'net{n}_{wp}_{st}', lm.network_circuit(n, wp, net, st))
    add(f'rank{n}_{wp}', lm.rank_circuit(n, wp))
for f in sorted(glob.glob(S + '/layermenu/best_*.json')) + sorted(glob.glob(S + '/cell33/thin_new/*.json'))[:12] + sorted(glob.glob(S + '/cell33/circuits/*.json')) + sorted(glob.glob(S + '/keyfix/adv_*.json')):
    try: add(os.path.basename(f), to_kf(json.load(open(f))))
    except Exception as e: print('skip', f, repr(e)[:80])
for f in sorted(glob.glob(S + '/layermenu/bzfam/sorter_*.json')) + [S + '/blockzero/sorter_4_3_1.json']:
    try: add('bz_' + os.path.basename(f), func_n.bz_to_kf(f))
    except Exception as e: print('skip', f, repr(e)[:80])
for r in fams:
    print(r['label'], f"n={r['n']} wp={r['wp']} N={r['N']} |R|={r['R']} |X|={r['X']} |RuX|={r['RX']} kill0={r['kill0']} kill1={r['kill1']} stage0min={r['stage0_min']} stage1min={r['stage1_min']}")
