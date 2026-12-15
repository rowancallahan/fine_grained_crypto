"""phi_run: per-layer Phi drop on all families.  usage: python3 phi_run.py [EXTRA_DIR_WITH_k8_data]  (default: scratchpad extraction of origin/lead/k8-column)
prints one line per circuit: name n w N Phi (5n-6)w-1 | per layer j: best-c drop / min-c drop | min_j best | check drop>=n+rl, Phi<=N."""
import sys, os, json, glob, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import phi_lib as P
D = os.path.join(HERE, '..', '..')
K8 = sys.argv[1] if len(sys.argv) > 1 else '/tmp/claude-0/s/485910380405/scratchpad/phi_x/sort_vs_check/data'

def fams(maxV=15):
    out = []
    import amort_lib as A
    for n in (2, 3, 4):
        for w in (2, 3, 4):
            if n * w > maxV: continue
            for var in ('xor', 'mux', 'prefix'):
                out.append((f'nat_{var}_{n}_{w}', A.build(n, w, var)))
    for n, w in ((2, 2), (2, 3), (3, 2), (3, 3), (2, 4), (2, 5), (4, 2), (3, 4)):
        for mask in ('gray', 'chain', 'layer'):
            out.append((f'xor_{mask}_{n}_{w}', A.build(n, w, 'xor', mask=mask)))
        if n == 2: out.append((f'gadget_{n}_{w}', A.build(n, w, 'xor', gadget=True)))
    sys.path.insert(0, os.path.join(D, 'layermenu')); import lm
    for n, w in ((3, 2), (3, 3), (4, 2)): out.append((f'rank_{n}_{w}', lm.rank_circuit(n, w)))
    for i, d in enumerate(json.load(open(os.path.join(D, 'experiments', 'circs_2_2_9.json')))): out.append((f'min22_{i}', d))
    for p in sorted(glob.glob(os.path.join(D, 'machine', 'circuits', 'sort_*_*.json'))):
        d = json.load(open(p)); n, w = d['n'], d['w']
        if n * w <= maxV and w >= 2 and n <= 8: out.append(('mach_' + os.path.basename(p)[5:-5], d))
    for p in sorted(glob.glob(os.path.join(D, 'twokey', 'newupper', 'circ_*.json'))):
        d = json.load(open(p))
        if d['n'] * d['w'] <= maxV: out.append(('new_' + os.path.basename(p)[5:-5], d))
    sys.path.insert(0, os.path.join(D, 'twokey')); import func_n
    for p in sorted(glob.glob(os.path.join(D, 'blockzero', 'sorter_*.json'))):
        out.append(('bz_' + os.path.basename(p)[7:-5], func_n.bz_to_kf(p)))
    pats = [os.path.join(K8, 'cell33', 'circuits', '*.json'), os.path.join(K8, 'cell33', '*.json'), os.path.join(K8, 'keystep', '*.json'),
            os.path.join(D, 'keyfix', 'adv_*.json'), os.path.join(D, 'twokey', 'adv_*.json'), os.path.join(D, 'layermenu', 'best*_*.json')]
    for pat in pats:
        for p in sorted(glob.glob(pat)):
            try: d = json.load(open(p))
            except Exception: continue
            if not isinstance(d, dict) or 'gates' not in d or 'n' not in d or 'outputs' not in d: continue
            if d['n'] * d['w'] > maxV: continue
            tag = os.path.basename(os.path.dirname(p)) + '/' + os.path.basename(p)[:-5]
            out.append((tag, d))
    return out

def run(name, d):
    c = P.norm_circ(d) if not ('n' in d and isinstance(d['gates'][0][2], tuple)) else d
    n, w = c['n'], c['w']
    if not P.sort_ok(c): return None
    b = P.phi_full(c)
    rows = [P.layer_drop(c, j, cc, b) for j in range(w) for cc in (0, 1)]
    per = []
    for j in range(w):
        r = [x for x in rows if x['j'] == j]
        per.append((max(x['drop'] for x in r), min(x['drop'] for x in r)))
    return dict(name=name, n=n, w=w, N=b['N'], Phi=b['Phi'], formula=(5 * n - 6) * w - 1, per=per,
                minbest=min(p[0] for p in per), minall=min(p[1] for p in per), slack=min(x['slack'] for x in rows),
                rlmax=max(x['rl'] for x in rows), Phi_le_N=b['Phi'] <= b['N'], target=5 * n - 6, chk=4 * (n - 1))

if __name__ == '__main__':
    res = []
    for name, d in fams():
        try: r = run(name, d)
        except Exception as e: print('ERR', name, repr(e)); continue
        if r is None: print('skip(not sorter)', name); continue
        res.append(r)
        print(f"{r['name']:34s} n={r['n']} w={r['w']} N={r['N']:4d} Phi={r['Phi']:3d} f={r['formula']:3d} per(best/min)={r['per']} minbest={r['minbest']} (target {r['target']}) minall={r['minall']} slack>={r['slack']} PhiLeN={r['Phi_le_N']}", flush=True)
    json.dump(res, open(os.environ.get('PHI_JSON', '/tmp/phi_run.json'), 'w'))   # then: python3 phi_summary.py $PHI_JSON
