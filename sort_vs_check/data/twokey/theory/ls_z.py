"""Annealing for kills(Z(0,0)) only at 3-bit keys (hunt for a family with kills <= 4).
usage: ls_z.py s iters seed start [temp] [freeze]   start in ripple|prefix|mux|masked_ripple|masked_prefix|masked_mux|rand
freeze=1 : never mutate gates that are u-only in the start circuit (restricted space: only gates reading x,y or descendants move)."""
import sys, os, json, random, time, numpy as np
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'); sys.path.insert(0, HERE)
import tk, kf, func
_menu = tk.menu
tk.menu = lambda w, **k: [i for i in _menu(w, **k) if i['name'] == 'Z0=0']
import ls
W = 3; V = 6
def lutop(op4): return op4[0] * 8 + op4[1] * 4 + op4[2] * 2 + op4[3]
def base_circuit(kind):
    return {'ripple': tk.ripple(W, 0), 'prefix': tk.prefix_sorter(W), 'mux': tk.ripple(W, 1)}[kind]
def masked(c, rng):
    """masked rewrite: X=x^h1, Y=y^h2 (h from lower variables), x'=X^h1, y'=Y^h2 replace x,y in all gates (functions unchanged)."""
    h1 = rng.choice([1, 2, 4, 5]); h2 = rng.choice([1, 2, 4, 5])
    gates = [((0, 1, 1, 0), 0, h1), ((0, 1, 1, 0), W, h2)]            # wires V, V+1
    gates += [((0, 1, 1, 0), V, h1), ((0, 1, 1, 0), V + 1, h2)]       # wires V+2 (=x), V+3 (=y)
    sh = 4
    mp = lambda a: (V + 2 if a == 0 else V + 3 if a == W else a if a < V else a + sh)
    for op, a, b in c['gates']: gates.append((op, mp(a), mp(b)))
    return gates
def start_genome(start, s, rng):
    kind = start.replace('masked_', '')
    if start == 'rand':
        ops = [rng.randrange(1, 15) for _ in range(s)]; A = [rng.randrange(V + i) for i in range(s)]; B = [rng.randrange(V + i) for i in range(s)]
        return ops, A, B
    c = base_circuit(kind)
    gates = masked(c, rng) if start.startswith('masked') else c['gates']
    ops = [lutop(g[0]) for g in gates]; A = [g[1] for g in gates]; B = [g[2] for g in gates]
    while len(ops) < s:
        n = V + len(ops); ops.append(rng.randrange(1, 15)); A.append(rng.randrange(n)); B.append(rng.randrange(n))
    return ops, A, B
def main():
    s, iters, seed = map(int, sys.argv[1:4]); start = sys.argv[4]
    temp = float(sys.argv[5]) if len(sys.argv) > 5 else 0.6; freeze = int(sys.argv[6]) if len(sys.argv) > 6 else 0
    rng = random.Random(seed); E = ls.Eval(W); assert len(E.items) == 1
    ops, A, B = start_genome(start, s, rng)
    s = len(ops)
    movable = list(range(s))
    if freeze:
        T = E.tables(ops, A, B); idx = np.arange(E.R)
        dep = lambda wi: any(np.any(T[wi][idx] != T[wi][idx ^ (1 << (V - 1 - v))]) for v in (0, W))
        movable = [i for i in range(s) if dep(V + i) or i >= len(start_genome(start, 0, random.Random(0))[0])]
    MW = float(os.environ.get('MW', '25'))
    def cost(sc): return MW * sc[0] + 30 * sc[1][0] + 0.01 * sc[2]
    cur = E.score(ops, A, B); cc = cost(cur); best = (cc, list(ops), list(A), list(B), cur)
    bestok = best if cur[0] == 0 else None
    t0 = time.time()
    for it in range(iters):
        i = rng.choice(movable); old = (ops[i], A[i], B[i]); r = rng.random()
        if r < 0.3: ops[i] = rng.randrange(1, 15)
        elif r < 0.65: A[i] = rng.randrange(V + i)
        elif r < 0.95: B[i] = rng.randrange(V + i)
        else: A[i] = rng.randrange(V + i); B[i] = rng.randrange(V + i); ops[i] = rng.randrange(1, 15)
        sc = E.score(ops, A, B); nc = cost(sc); Tm = temp * (1 - it / iters) + 0.01
        if nc <= cc or rng.random() < np.exp(-(nc - cc) / (Tm * 10)):
            cur, cc = sc, nc
            if cc < best[0]: best = (cc, list(ops), list(A), list(B), sc)
            if sc[0] == 0 and (bestok is None or cc < bestok[0]): bestok = (cc, list(ops), list(A), list(B), sc)
        else: ops[i], A[i], B[i] = old
    if bestok is None: print(json.dumps({'s': s, 'seed': seed, 'start': start, 'result': 'NO_VALID'})); return
    cc, ops, A, B, sc = bestok
    print(json.dumps({'s': s, 'seed': seed, 'start': start, 'freeze': freeze, 'missing': sc[0], 'Z00_kills': sc[1][0], 'N0': sc[2], 'ops': ops, 'A': A, 'B': B, 'secs': round(time.time() - t0)}), flush=True)
main()
