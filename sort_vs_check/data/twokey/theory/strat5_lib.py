"""strat5: pairwise reduction numerics.  n-key circuits in kf format (var i*w+j, tops = i*w)."""
import sys, os, json, itertools, glob
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..'))
import kf

def load(path):
    d = json.load(open(path))
    if 'n' not in d: return None
    return {'n': d['n'], 'w': d['w'], 'gates': [(tuple(o), a, b) for o, a, b in d['gates']], 'outputs': d['outputs']}

class Fam:
    def __init__(s, c):
        s.c = c; s.n, s.w = c['n'], c['w']; s.V = s.n * s.w
        s.cols = kf.evaluate(c)
        s.tops = [i * s.w for i in range(s.n)]
        s.triv0 = kf.trivset(s.cols[:s.V])
        s.reps = []  # gate wire indices of first occurrences of nontrivial classes
        seen = set(s.triv0)
        for gi, t in enumerate(s.cols[s.V:]):
            nt = kf.norm(t)
            if nt in seen: continue
            seen.add(nt); s.reps.append(gi + s.V)
        s.gate = {gi + s.V: g for gi, g in enumerate(c['gates'])}
        s.R = {r for r in s.reps if any(x in s.tops for x in s.gate[r][1:])}
        outs = {kf.norm(s.cols[s.outputs_top(i)]) for i in range(s.n)}
        s.X = {r for r in s.reps if kf.norm(s.cols[r]) in outs}
        s.N = len(s.reps)
    def outputs_top(s, i): return s.c['outputs'][i * s.w]
    def D(s, fixed):
        """set of reps dying under fixed (dict var->bit); gate-order first occurrences survive"""
        sel = kf.restrict_mask(s.n, s.w, fixed)
        free = [s.cols[v][sel] for v in range(s.V) if v not in fixed]
        tr = kf.trivset(free) if free else {kf.norm(np.zeros(int(sel.sum()), dtype=np.uint8))}
        tr.add(kf.norm(np.zeros(int(sel.sum()), dtype=np.uint8)))
        seen = set(); dead = set()
        for r in s.reps:
            im = kf.norm(s.cols[r][sel])
            if im in tr or im in seen: dead.add(r)
            else: seen.add(im)
        return dead
    def Z(s, c, keys=None):
        keys = range(s.n) if keys is None else keys
        return {s.tops[i]: c for i in keys}

def families():
    base = os.path.join(HERE, '..', '..')
    out = []
    for f in sorted(glob.glob(base + '/layermenu/*.json') + glob.glob(base + '/cell33/circuits/*.json') +
                    glob.glob(base + '/twokey/adv_*.json') + glob.glob(base + '/layermenu/bzfam/*.json')):
        try: c = load(f)
        except Exception: continue
        if c and c['n'] >= 3 and c['n'] * c['w'] <= 12 and 'outputs' in c: out.append((os.path.basename(f), c))
    for n, w in [(3, 2), (3, 3), (4, 2), (4, 3), (5, 2), (3, 4)]:
        out.append((f'net_{n}_{w}', kf.network_sorter(n, w)))
    return out

def load_bz(path):
    """blockzero sorter format -> kf format (var i*w+j, j=0 top)"""
    d = json.load(open(path)); n, ny, w = d['nx'], d['ny'], d['w']; V = n + ny
    m = {0: -1}
    for i in range(n):
        for j in range(w):
            wire = (ny + 1 + i) if j == 0 else (1 + i * (w - 1) + (j - 1))
            m[wire] = i * w + j
    gates = []
    for k, (op, a, b) in enumerate(d['gates']):
        if op == 'xor': o = (0, 1, 1, 0)
        else:
            i, j = int(op[3]), int(op[4]); o = tuple(int(((p ^ i) & (q ^ j))) for p in (0, 1) for q in (0, 1))
        gates.append((o, m[a], m[b])); m[1 + V + k] = V + k
    return {'n': n, 'w': w, 'gates': gates, 'outputs': [m[x] for x in d['outputs']]}
