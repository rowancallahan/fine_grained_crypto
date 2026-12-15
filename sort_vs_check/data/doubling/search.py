"""Simulated-annealing local search over straight-line circuits that keep all sorter outputs as wires.
modes: Dslack<k>  minimise max_c D_c = N - N(L0) - N(Hc) subject to N <= N_start + k
       Nmin       minimise N (D reported afterwards)
usage: python3 search.py n W start mode seconds seed   (start: xor|mux|lsb|msb|plain|opt9)"""
import sys, time, math, random, json, os
from dl import *

def start_circuit(n, W, name):
    if name == 'xor': return network(n, W, 0)
    if name == 'mux': return network(n, W, 1)
    if name == 'lsb': return from_sort2(W, 'lsb')
    if name == 'msb': return from_sort2(W, 'msb')
    if name == 'plain': return from_plain(os.path.join(HERE, f'plain_{n}_{W}.json'))
    if name == 'opt9': return all_9()[0]
    raise ValueError(name)

def evaluate(ctx, c):
    T = tables(c)
    if not has_sorter(ctx, T): return None
    r = analyze(ctx, c, T)
    return r

def mutate(c, rng):
    g = [list(x) for x in c['gates']]; V = c['n'] * c['W']; G = len(g)
    outs = c.get('outputs')
    m = rng.random()
    def fix(g):  # no outputs tracked after mutation
        return {'n': c['n'], 'W': c['W'], 'gates': [tuple(x) for x in g], 'outputs': None}
    if m < 0.25:
        t = rng.randrange(G); g[t][2] = rng.randrange(16)
    elif m < 0.6:
        t = rng.randrange(G); k = rng.randrange(2); g[t][k] = rng.choice([-1] + list(range(V + t))) if rng.random() < .05 else rng.randrange(V + t)
    elif m < 0.75:
        L = V + G; a, b = rng.randrange(L), rng.randrange(L)
        if a == b: return None
        g.append([a, b, rng.choice([AND, OR, XOR, ANDN, 2, 1, 7, 9, 11, 13])])
    else:
        t = rng.randrange(G)
        for x in g:
            for k in (0, 1):
                if x[k] == V + t: x[k] = rng.randrange(V + t)
        del g[t]
        for x in g:
            for k in (0, 1):
                if x[k] > V + t: x[k] -= 1
    return fix(g)

def run(n, W, start, mode, secs, seed):
    rng = random.Random(seed); ctx = Ctx(n, W)
    c = start_circuit(n, W, start); r = evaluate(ctx, c); N0 = r['N']
    slack = int(mode[6:]) if mode.startswith('Dslack') else 0
    def obj(r):
        if mode == 'Nmin': return r['N'] + 0.01 * max(r['D_H0'], r['D_H1'])
        return max(r['D_H0'], r['D_H1']) + 100 * max(0, r['N'] - (N0 + slack))
    cur, f = r, obj(r); best = (f, c, r); t0 = time.time(); it = 0
    while time.time() - t0 < secs:
        it += 1
        temp = 0.6 * (1 - (time.time() - t0) / secs) + 0.02
        c2 = mutate(c, rng)
        if c2 is None: continue
        r2 = evaluate(ctx, c2)
        if r2 is None: continue
        f2 = obj(r2)
        if f2 <= f or rng.random() < math.exp((f - f2) / temp):
            c, r, f = c2, r2, f2
            if f < best[0]: best = (f, c, r)
    f, c, r = best
    assert r['ok_L0'] and r['ok_H0'] and r['ok_H1'] and r['sorter']
    return dict(n=n, W=W, start=start, mode=mode, seed=seed, iters=it, N_start=N0, N=r['N'], N_L0=r['N_L0'], N_H0=r['N_H0'], N_H1=r['N_H1'],
                D0=r['D_H0'], D1=r['D_H1'], ov0=r['ov_H0'], ov1=r['ov_H1'], mL0=r['m_L0'], mH0=r['m_H0'], mH1=r['m_H1'],
                gates=[list(x) for x in c['gates']])

if __name__ == '__main__':
    n, W, start, mode, secs, seed = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4], float(sys.argv[5]), int(sys.argv[6])
    print(json.dumps(run(n, W, start, mode, secs, seed)))
