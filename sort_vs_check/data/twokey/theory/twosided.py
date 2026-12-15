"""Two-sided analysis at the n-key top layer.  For each family and side c: D_c (dying classes), R, X, slack_c = kill_c - |R u X|,
forced-death inputs P_c of the top-output gates (Lemma O):  AND/OR-type non-reader output gate -> both member inputs on its ACTIVE side;
XOR-type -> the later member input on BOTH sides.  Checks P_c subset D_c and records |P_0|, |P_1|, per-output sides."""
import sys, os, json, glob, itertools, collections
S = '/tmp/claude-0/s/485910380405/scratchpad/k8dir/sort_vs_check/data'
sys.path.insert(0, S + '/layermenu'); sys.path.insert(0, S + '/keyfix'); sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import numpy as np, kf, lm, func_n
def to_kf(d):
    d = dict(d); d['gates'] = [(tuple(op), a, b) for op, a, b in d['gates']]; return d
def analyse(c):
    n, wp = c['n'], c['w']; V = n * wp; cols = kf.evaluate(c)
    if not kf.sort_ok(c, cols): return None
    tops = [i * wp for i in range(n)]
    triv0 = kf.trivset(cols[:V]); topn = {kf.norm(cols[t]) for t in tops}
    outs = [c['outputs'][i * wp] for i in range(n)]
    Xc = {kf.norm(cols[o]) for o in outs} - triv0
    first = {}; order = []
    for gi, (op, a, b) in enumerate(c['gates']):
        wi = V + gi; nn = kf.norm(cols[wi])
        if nn in triv0 or nn in first: continue
        first[nn] = gi; order.append(nn)
    def isreader(gi):
        op, a, b = c['gates'][gi]
        return (a >= 0 and kf.norm(cols[a]) in topn) or (b >= 0 and kf.norm(cols[b]) in topn)
    R = {nn for nn in order if isreader(first[nn])}
    res = {'n': n, 'wp': wp, 'N': len(order), 'R': len(R), 'X': len(Xc), 'RX': len(R | Xc)}
    D = {}
    for cc in (0, 1):
        idx, surv = lm.residual_idx(V, {t: ('c', cc) for t in tops})
        trv = {kf.norm(np.zeros(len(idx), dtype=np.uint8))} | {kf.norm(cols[v][idx]) for v in range(V)}
        seen = set(); dead = set()
        for nn in order:
            im = kf.norm(cols[V + first[nn]][idx])
            if im in trv or im in seen: dead.add(nn)
            seen.add(im)
        D[cc] = dead; res[f'kill{cc}'] = len(dead); res[f'slack{cc}'] = len(dead) - len(R | Xc)
    # Lemma O inputs
    P = {0: set(), 1: set()}; sides = []; nonreader = 0
    for o in Xc:
        gi = first[o]; op, a, b = c['gates'][gi]
        if isreader(gi): sides.append('R'); continue
        nonreader += 1
        s1 = sum(op)
        ins = []
        for w_ in (a, b):
            if w_ >= V: ins.append((w_, kf.norm(cols[w_])))
        if s1 in (0, 4): sides.append('?'); continue
        if s1 == 2:
            if op in ((0, 1, 1, 0), (1, 0, 0, 1)):   # XOR-type
                sides.append('X')
                if ins:
                    late = max(ins)[1]
                    for cc in (0, 1): P[cc].add(late)
            else: sides.append('?')
            continue
        # AND/OR-type: active output value
        va = 1 if s1 == 1 else 0
        vals = [int(cols[V + gi][np.argmax(np.array([all(((r >> (V - 1 - t)) & 1) == cc for t in tops) for r in range(1 << V)]))]) for cc in (0, 1)]
        side = [cc for cc in (0, 1) if vals[cc] == va]
        sides.append('A%d' % side[0] if side else '?')
        for cc in side:
            for _, nn in ins: P[cc].add(nn)
    ok = all(P[cc] <= D[cc] for cc in (0, 1))
    res.update({'sides': sorted(sides), 'nonreader_outputs': nonreader, 'P0': len(P[0] - (R | Xc)), 'P1': len(P[1] - (R | Xc)),
                'P0all': len(P[0]), 'P1all': len(P[1]), 'P_subset_D': ok})
    return res
fams = []
def add(lab, c):
    try: r = analyse(c)
    except Exception as e: print('skip', lab, repr(e)[:100]); return
    if r: r['label'] = lab; fams.append(r)
if __name__ == '__main__':
    for (n, wp, size) in ((3, 2, 3), (3, 3, 3), (4, 2, 5), (4, 3, 5)):
        for net in lm.all_networks(n, size)[:2]:
            for st in ('xor', 'mux', 'pxor'): add(f'net{n}_{wp}_{st}', lm.network_circuit(n, wp, net, st))
        add(f'rank{n}_{wp}', lm.rank_circuit(n, wp))
    for f in sorted(glob.glob(S + '/layermenu/best_*.json')) + sorted(glob.glob(S + '/cell33/thin_new/*.json'))[:16] + sorted(glob.glob(S + '/cell33/circuits/*.json')) + sorted(glob.glob(S + '/keyfix/adv_*.json')):
        try: add(os.path.basename(f), to_kf(json.load(open(f))))
        except Exception as e: print('skip', f, repr(e)[:80])
    for f in sorted(glob.glob(S + '/layermenu/bzfam/sorter_*.json')) + [S + '/blockzero/sorter_4_3_1.json']:
        try: add('bz_' + os.path.basename(f), func_n.bz_to_kf(f))
        except Exception as e: print('skip', f, repr(e)[:80])
    for r in fams:
        print(r['label'], 'n=%d wp=%d |RuX|=%d kill0=%d kill1=%d slack=(%d,%d) sides=%s P(new)=(%d,%d) P(all)=(%d,%d) P<=D:%s' % (r['n'], r['wp'], r['RX'], r['kill0'], r['kill1'], r['slack0'], r['slack1'], ','.join(r['sides']), r['P0'], r['P1'], r['P0all'], r['P1all'], r['P_subset_D']))
    print('P subset D holds in', sum(r['P_subset_D'] for r in fams), 'of', len(fams))
    print('min over families of slack0+slack1:', min(r['slack0'] + r['slack1'] for r in fams))
    print('families with Pnew0+Pnew1 >= n:', sum(1 for r in fams if r['P0'] + r['P1'] >= r['n']), 'of', len(fams))
