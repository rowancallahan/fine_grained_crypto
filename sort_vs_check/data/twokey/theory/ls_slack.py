"""Annealing for SLACK = kills(Z(0,0)) - |R u {A,O}| (aliases of x,y count as literals) at 3-bit keys.  Goal: slack <= 0 (counterexample to AM-0).
usage: ls_slack.py iters seed start [temp]   start in ripple|prefix|mux|mask_*   (cap via env CAP seconds)"""
import sys, os, json, random, time, numpy as np
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'); sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tk, kf, ls, peel, ls_peel_helpers as H
W = 3; V = 6; R = 64
def lutop(op4): return op4[0] * 8 + op4[1] * 4 + op4[2] * 2 + op4[3]
def main():
    iters, seed = int(sys.argv[1]), int(sys.argv[2]); start = sys.argv[3]; temp = float(sys.argv[4]) if len(sys.argv) > 4 else 0.6
    rng = random.Random(seed); _m = tk.menu; tk.menu = lambda w, **k: []
    E = ls.Eval(W); tk.menu = _m
    r = np.arange(R); zi = peel.zero_idx(W, [0])
    bit = lambda v: ((r >> (V - 1 - v)) & 1).astype(np.uint8)
    zero = bytes(np.packbits(np.zeros(R, dtype=np.uint8)).tobytes())
    nrm = lambda t: np.packbits(t ^ t[0]).tobytes()
    litcls = {nrm(bit(0)), nrm(bit(W))}
    A_c = nrm(bit(0) & bit(W)); O_c = nrm(bit(0) | bit(W))
    triv_img = {zero} | {nrm(bit(v)[zi]) for v in range(V)}
    triv_full = {zero} | {nrm(bit(v)) for v in range(V)}
    base = {'ripple': tk.ripple(W, 0), 'prefix': tk.prefix_sorter(W), 'mux': tk.ripple(W, 1)}
    kind = start.replace('mask_', ''); c = base[kind]
    gates = H.mask_every_layer(c, W, rng)['gates'] if start.startswith('mask_') else c['gates']
    ops = [lutop(g[0]) for g in gates]; A = [g[1] for g in gates]; B = [g[2] for g in gates]; s = len(ops)
    def score(ops, A, B):
        T = E.tables(ops, A, B); Tn = T ^ T[:, :1]
        packs = [np.packbits(row).tobytes() for row in Tn]
        gp = packs[V:]
        have = set(gp) | E.triv0
        missing = sum(1 for t in E.tnorm if t not in have)
        wire_lit = [packs[v] in litcls for v in range(V)]   # wires equal to +-x or +-y (vars 0 and W only)
        wire_lit = [(p in litcls) for p in packs]
        seen = {}; seen_img = set(); dead = 0; K = set()
        for gi in range(s):
            n = gp[gi]
            if n in triv_full or n in seen: continue
            seen[n] = gi
            img = np.packbits(T[V + gi][zi] ^ T[V + gi][zi][0]).tobytes()
            if img in triv_img or img in seen_img: dead += 1
            seen_img.add(img)
            if wire_lit[A[gi]] or wire_lit[B[gi]]: K.add(n)
        for n in (A_c, O_c):
            if n in seen: K.add(n)
        return missing, dead, len(K)
    def cost(sc): m, d, k = sc; return 25 * m + 30 * (d - k)
    cur = score(ops, A, B); cc = cost(cur); best = (cc, list(ops), list(A), list(B), cur) if cur[0] == 0 else None
    t0 = time.time(); cap = float(os.environ.get('CAP', '100'))
    for it in range(iters):
        i = rng.randrange(s); old = (ops[i], A[i], B[i]); q = rng.random()
        if q < 0.3: ops[i] = rng.randrange(1, 15)
        elif q < 0.65: A[i] = rng.randrange(V + i)
        elif q < 0.95: B[i] = rng.randrange(V + i)
        else: A[i] = rng.randrange(V + i); B[i] = rng.randrange(V + i); ops[i] = rng.randrange(1, 15)
        sc = score(ops, A, B); nc = cost(sc); Tm = temp * (1 - it / iters) + 0.01
        if nc <= cc or rng.random() < np.exp(-(nc - cc) / (Tm * 10)):
            cur, cc = sc, nc
            if sc[0] == 0 and (best is None or cc < best[0]): best = (cc, list(ops), list(A), list(B), sc)
        else: ops[i], A[i], B[i] = old
        if time.time() - t0 > cap: break
    if best is None: print(json.dumps({'result': 'NO_VALID'})); return
    cc, o, a, b, sc = best
    print(json.dumps({'seed': seed, 'start': start, 'missing': sc[0], 'kills': sc[1], 'K': sc[2], 'slack': sc[1] - sc[2], 'ops': o, 'A': a, 'B': b, 'iters': it}))
main()
