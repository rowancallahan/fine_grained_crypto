"""Common loader + comparison-detection for 3-key B2 sorters.
Circuit = (n, w, gates[(a,b,op4)], outs). Wire t<n*w: input, key i bit j (j=0 MSB) = i*w+j; gate g -> wire n*w+g.
op4 index 2*va+vb. Truth tables are python ints (bitsets over all 2^(n*w) inputs; input p = bit p of the row index)."""
import json, glob, os, sys, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.abspath(os.path.join(HERE, '..', '..'))
NAND = (1, 1, 1, 0)

def var_tables(N):
    rows = 1 << N; V = []
    for p in range(N):
        unit = ((1 << (1 << p)) - 1) << (1 << p); L = 1 << (p + 1); v = unit
        while L < rows: v |= v << L; L *= 2
        V.append(v)
    return V

def wires(n, w, gates):
    N = n * w; M = (1 << (1 << N)) - 1; V = var_tables(N); tt = list(V)
    for a, b, op in gates:
        A, B = tt[a], tt[b]; nA, nB = M ^ A, M ^ B; r = 0
        if op[0]: r |= nA & nB
        if op[1]: r |= nA & B
        if op[2]: r |= A & nB
        if op[3]: r |= A & B
        tt.append(r)
    return tt, M

def pred_table(f, R):
    t = 0
    for r in range(R):
        if f(r): t |= 1 << r
    return t

def r_key(r, i, w):
    return sum((((r >> (i * w + j)) & 1) << (w - 1 - j)) for j in range(w))

def comparison_targets(n, w):
    """name -> table for LT_t(i,j), LE_t(i,j), i<j, t=1..w (compare top-t-bit prefixes).
    LT(j,i)=~LE(i,j), LE(j,i)=~LT(i,j), so storing i<j and matching up to complement covers all orientations."""
    N = n * w; R = 1 << N; M = (1 << R) - 1; out = {}
    K = [[r_key(r, i, w) for r in range(R)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            for t in range(1, w + 1):
                sh = w - t
                out[('LT', i, j, t)] = pred_table(lambda r: (K[i][r] >> sh) < (K[j][r] >> sh), R)
                out[('LE', i, j, t)] = pred_table(lambda r: (K[i][r] >> sh) <= (K[j][r] >> sh), R)
    return out, M

def verify_sorter(n, w, gates, outs):
    tt, M = wires(n, w, gates); N = n * w; R = 1 << N
    K = [[r_key(r, i, w) for r in range(R)] for i in range(n)]
    S = [sorted(K[i][r] for i in range(n)) for r in range(R)]
    for i in range(n):
        for j in range(w):
            tgt = pred_table(lambda r: (S[r][i] >> (w - 1 - j)) & 1, R)
            if tt[outs[i * w + j]] != tgt: return False
    return True

def to_b2_tuple(g): return (int(g[0]), int(g[1]), tuple(g[2]))
def load_machine_json(f):
    d = json.load(open(f)); return d['n'], d.get('w', d.get('k')), [to_b2_tuple(g) for g in d['gates']], list(d['outputs'])
def load_newupper(f):
    d = json.load(open(f)); return d['n'], d['w'], [(g[1], g[2], tuple(g[0])) for g in d['gates']], list(d['outputs'])

def pool(n, w):
    res = []; seen = set()
    def add(name, gates, outs):
        key = (tuple(gates), tuple(outs))
        if key in seen: return
        seen.add(key)
        if not verify_sorter(n, w, gates, outs): print('  NOSORT', name, file=sys.stderr); return
        res.append((name, gates, outs))
    f = f'{DATA}/machine/circuits/sort_{n}_{w}.json'
    if os.path.exists(f):
        _, _, g, o = load_machine_json(f); add('machine/best', g, o)
    for f in sorted(glob.glob(f'{DATA}/machine/population/sorters_{n}_{w}.jsonl')):
        for k, l in enumerate(open(f)):
            d = json.loads(l); add(f'population#{k}', [to_b2_tuple(g) for g in d['gates']], list(d['outputs']))
    for f in sorted(glob.glob(f'{DATA}/twokey/newupper/circ_{n}_{w}_*.json')):
        _, _, g, o = load_newupper(f); add('newupper/' + os.path.basename(f)[:-5], g, o)
    for f in sorted(glob.glob(f'{DATA}/machine/nand/circ_sort_{n}_{w}_*.json')):
        _, _, g, o = load_machine_json(f); add('nand/' + os.path.basename(f)[9:-5], g, o)
    for f in sorted(glob.glob(f'{DATA}/nand/keykill/out/*.json')) + sorted(glob.glob(f'{DATA}/nand/keystep_adv/*.json')):
        try:
            d = json.load(open(f))
            if not isinstance(d, dict) or d.get('n') != n or d.get('w') != w: continue
            g = d.get('gate_list') or d.get('gates'); o = d.get('outputs')
            if not o or not isinstance(g, list): continue
            add('nand/' + f.split('/')[-2] + '/' + os.path.basename(f)[:-5], [(x[0], x[1], NAND) for x in g], o)
        except Exception: pass
    for f in sorted(glob.glob(f'{DATA}/nand/width/out/{n}_{w}__*.txt')):
        L = open(f).read().split('\n'); o = list(map(int, L[1].split()))
        g = [tuple(map(int, x.split())) for x in L[2:] if x.strip()]
        add('nand/width/' + os.path.basename(f)[:-4], [(x[0], x[1], NAND) for x in g], o)
    return res

def live_gates(n, w, gates, outs):
    N = n * w; st = list(outs); seen = set()
    while st:
        x = st.pop()
        if x < N or x in seen: continue
        seen.add(x); a, b, _ = gates[x - N]; st += [a, b]
    return seen

def detect(n, w, gates, outs, targets=None):
    tt, M = wires(n, w, gates)
    T, _ = targets or comparison_targets(n, w)
    inv = {}
    for k, t in T.items():
        inv.setdefault(t, []).append(k); inv.setdefault(M ^ t, []).append(k)
    live = live_gates(n, w, gates, outs); hits = {}
    for x in sorted(live):
        if tt[x] in inv: hits[x] = inv[tt[x]]
    return hits
