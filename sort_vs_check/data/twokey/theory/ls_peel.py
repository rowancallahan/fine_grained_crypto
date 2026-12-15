"""Annealing over full w-bit two-key families for the PEEL objective.  usage: ls_peel.py w s iters seed start mode [temp]
start: ripple|prefix|mux|mask_ripple|mask_prefix|mux (mask_* = masked rewrite at every layer); mode: tot (min sum of peel kills), cnt (min #layers with kill>=6, then sum), min (min of the smallest layer kill)."""
import sys, os, json, random, time, numpy as np
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'); sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tk, kf, ls, peel
def lutop(op4): return op4[0] * 8 + op4[1] * 4 + op4[2] * 2 + op4[3]
def masked_all(c, w, rng):
    V = 2 * w; gates = []; mp = {}
    lows = lambda j: [v for v in range(V) if v % w > j]   # bits strictly lower than layer j (both keys)
    n = V
    for j in range(w - 1):
        h1 = rng.choice(lows(j)); h2 = rng.choice(lows(j))
        gates += [((0, 1, 1, 0), j, h1), ((0, 1, 1, 0), w + j, h2)]
        gates += [((0, 1, 1, 0), n, h1), ((0, 1, 1, 0), n + 1, h2)]
        mp[j] = n + 2; mp[w + j] = n + 3; n += 4   # placeholder; fixed below
    return gates, mp
def build_masked(c, w, rng):
    V = 2 * w; pre = []; sub = {}
    n = V
    for j in range(w - 1):
        cand = [v for v in range(V) if v % w > j]
        h1 = rng.choice(cand); h2 = rng.choice(cand)
        pre += [((0, 1, 1, 0), j, h1), ((0, 1, 1, 0), w + j, h2), ((0, 1, 1, 0), n, h1), ((0, 1, 1, 0), n + 1, h2)]
        sub[j] = n + 2; sub[w + j] = n + 3; n += 4
    off = len(pre)
    f = lambda a: sub.get(a, a) if a < V else a + off
    return pre + [(op, f(a), f(b)) for op, a, b in c['gates']]
def peel_eval(E, ops, A, B, idxs, trivs, w):
    T = E.tables(ops, A, B); V = E.V
    Tn = T ^ T[:, :1]
    packs = [r.tobytes() for r in np.packbits(Tn[V:], axis=1)]
    missing = sum(1 for t in E.tnorm if t not in set(packs) | E.triv0)
    Ns = []
    for j in range(w):
        Rj = T[V:][:, idxs[j]]; Rj = Rj ^ Rj[:, :1]
        pk = [r.tobytes() for r in np.packbits(Rj, axis=1)]
        Ns.append(len(set(pk) - trivs[j]))
    return missing, Ns
def main():
    w, s, iters, seed = map(int, sys.argv[1:5]); start = sys.argv[5]; mode = sys.argv[6]; temp = float(sys.argv[7]) if len(sys.argv) > 7 else 0.6
    rng = random.Random(seed); V = 2 * w
    tk_menu = tk.menu; tk.menu = lambda w_, **k: []
    E = ls.Eval(w); tk.menu = tk_menu
    R = 1 << V; r = np.arange(R)
    idxs = []; trivs = []
    for j in range(w):
        m = 0
        for q in range(j): m |= (1 << (V - 1 - q)) | (1 << (V - 1 - (w + q)))
        idx = r & ~m; idxs.append(idx)
        t = {bytes(np.packbits(np.zeros(R, dtype=np.uint8)).tobytes())}
        # trivial classes on the restricted cube: zero + literals of variables (all variables; fixed ones are constant -> zero)
        t = set(); tab0 = np.zeros(R, dtype=np.uint8)
        t.add(np.packbits(tab0).tobytes())
        for v in range(V):
            lit = ((r >> (V - 1 - v)) & 1).astype(np.uint8)[idx]; lit = lit ^ lit[0]; t.add(np.packbits(lit).tobytes())
        trivs.append(t)
    base = {'ripple': tk.ripple(w, 0), 'prefix': tk.prefix_sorter(w), 'mux': tk.ripple(w, 1)}
    kind = start.replace('mask_', '')
    c = base[kind]
    gates = build_masked(c, w, rng) if start.startswith('mask_') else c['gates']
    ops = [lutop(g[0]) for g in gates]; A = [g[1] for g in gates]; B = [g[2] for g in gates]
    while len(ops) < s:
        n = V + len(ops); ops.append(rng.randrange(1, 15)); A.append(rng.randrange(n)); B.append(rng.randrange(n))
    s = len(ops)
    def cost(m, Ns):
        ks = [Ns[j] - Ns[j + 1] for j in range(w - 1)]
        if mode == 'tot': v = sum(ks)
        elif mode == 'cnt': v = 20 * sum(1 for k in ks if k >= 6) + sum(ks) * 0.3
        else: v = 4 * min(ks) + 0.1 * sum(ks)
        return 25 * m + 3 * v
    cur = peel_eval(E, ops, A, B, idxs, trivs, w); cc = cost(*cur); bestok = (cc, list(ops), list(A), list(B), cur) if cur[0] == 0 else None
    t0 = time.time()
    for it in range(iters):
        i = rng.randrange(s); old = (ops[i], A[i], B[i]); q = rng.random()
        if q < 0.3: ops[i] = rng.randrange(1, 15)
        elif q < 0.65: A[i] = rng.randrange(V + i)
        elif q < 0.95: B[i] = rng.randrange(V + i)
        else: A[i] = rng.randrange(V + i); B[i] = rng.randrange(V + i); ops[i] = rng.randrange(1, 15)
        sc = peel_eval(E, ops, A, B, idxs, trivs, w); nc = cost(*sc); Tm = temp * (1 - it / iters) + 0.01
        if nc <= cc or rng.random() < np.exp(-(nc - cc) / (Tm * 10)):
            cur, cc = sc, nc
            if sc[0] == 0 and (bestok is None or cc < bestok[0]): bestok = (cc, list(ops), list(A), list(B), sc)
        else: ops[i], A[i], B[i] = old
        if time.time() - t0 > float(os.environ.get('CAP', '100')): break
    if bestok is None: print(json.dumps({'w': w, 'result': 'NO_VALID'})); return
    cc, ops, A, B, sc = bestok; Ns = sc[1]
    circ = {'n': 2, 'w': w, 'gates': [(((o >> 3) & 1, (o >> 2) & 1, (o >> 1) & 1, o & 1), a, b) for o, a, b in zip(ops, A, B)], 'outputs': None}
    print(json.dumps({'w': w, 's': s, 'seed': seed, 'start': start, 'mode': mode, 'N': Ns, 'kills': [Ns[j] - Ns[j + 1] for j in range(w - 1)], 'sumk': Ns[0] - Ns[-1], 'ops': ops, 'A': A, 'B': B, 'iters_done': it}))
main()
