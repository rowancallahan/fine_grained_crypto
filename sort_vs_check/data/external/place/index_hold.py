"""Index-holding test on verified sorters (pool from comparisons/cmplib.py).
(1) rank-indicator wires [rank_t(k_i)=r] (up to complement), full domain (stable ranks) and distinct-prefix domain;
    min k such that k live gate wires separate the n! sorting permutations on distinct-key inputs.
(2) min vertex cut between the top-(w-1)-bit inputs and the lowest-bit outputs.
usage: index_hold.py n w [maxk] [limit]   -> prints table, writes index_hold_{n}_{w}.json"""
import sys, os, itertools, json
import numpy as np, networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'comparisons'))
from cmplib import pool, wires, live_gates

def tt_array(tt, R): return np.array([(tt >> x) & 1 for x in range(R)], dtype=np.uint8)

def setup(n, w):
    R = 1 << (n * w)
    K = np.array([[sum((((x >> (i * w + j)) & 1) << (w - 1 - j)) for j in range(w)) for i in range(n)] for x in range(R)])
    perm_id = {p: k for k, p in enumerate(itertools.permutations(range(n)))}
    info = {}
    for t in range(1, w + 1):
        P = K >> (w - t)
        rank = np.zeros((R, n), dtype=int)
        for i in range(n):
            for j in range(n):
                if j != i: rank[:, i] += (P[:, j] < P[:, i]) | ((P[:, j] == P[:, i]) & (j < i))
        distinct = np.array([len(set(r)) == n for r in P])
        info[t] = (rank, distinct)
    rank, distinct = info[w]
    perm_lab = np.array([perm_id[tuple(np.argsort(rank[x]))] if distinct[x] else -1 for x in range(R)])  # order[r]=i
    return R, K, info, perm_lab

def analyse(n, w, name, gates, outs, S, maxk):
    R, K, info, perm_lab = S
    tt, M = wires(n, w, gates); N = n * w
    live = sorted(live_gates(n, w, gates, outs))
    A = {x: tt_array(tt[x], R) for x in live}
    res = {'name': name, 'size': len(gates), 'live': len(live)}
    # (1a) rank indicators
    for t in range(1, w + 1):
        rank, distinct = info[t]
        full = set(); dist = set()
        for i in range(n):
            for r in range(n):
                tg = (rank[:, i] == r).astype(np.uint8)
                for x in live:
                    a = A[x]
                    if np.array_equal(a, tg) or np.array_equal(a, 1 - tg): full.add((x, i, r))
                    if distinct.any() and (np.array_equal(a[distinct], tg[distinct]) or np.array_equal(a[distinct], 1 - tg[distinct])): dist.add((x, i, r))
        res[f'rankwires_full_t{t}'] = len({x for x, _, _ in full}); res[f'rankwires_dist_t{t}'] = len({x for x, _, _ in dist})
    # (1b) min k wires separating permutations on distinct keys
    dm = perm_lab >= 0
    L = perm_lab[dm]; cols = {}
    for x in live:
        v = A[x][dm]
        key = v.tobytes(); key2 = (1 - v).astype(np.uint8).tobytes()
        if key not in cols and key2 not in cols: cols[key] = x
    ws = list(cols.items()); B = np.array([np.frombuffer(k, dtype=np.uint8) for k, _ in ws]).T.astype(np.int64)  # rows x wires
    nperm = len(set(L.tolist())); sep = None
    for k in range(1, maxk + 1):
        if 2 ** k < nperm: continue
        found = None
        for sub in itertools.combinations(range(B.shape[1]), k):
            code = B[:, list(sub)] @ (1 << np.arange(k))
            u = np.unique(code * nperm + L)
            if len(u) == len(np.unique(code)) :
                found = [ws[s][1] for s in sub]; break
        if found: sep = (k, found); break
    res['sep_min_k'] = sep[0] if sep else f'>{maxk}'; res['sep_wires'] = sep[1] if sep else None
    # (2) min vertex cut top-(w-1) inputs -> LSB outputs
    if w >= 2:
        G = nx.DiGraph(); inf = 10 ** 6
        def vin(x): return ('i', x)
        def vout(x): return ('o', x)
        snk0 = {outs[i * w + w - 1] for i in range(n)}
        for x in list(range(N)) + [N + g for g in range(len(gates)) if N + g in live]:
            G.add_edge(vin(x), vout(x), capacity=(inf if x in snk0 else 1))   # LSB output wires themselves are not cuttable
        for x in live:
            a, b, _ = gates[x - N]
            for s in (a, b): G.add_edge(vout(s), vin(x), capacity=inf)
        srcs = [i * w + j for i in range(n) for j in range(w - 1)]
        snks = [outs[i * w + w - 1] for i in range(n)]
        for s in srcs: G.add_edge('S', vin(s), capacity=inf)
        for s in snks: G.add_edge(vout(s), 'T', capacity=inf)
        res['cut_top_to_lsb'] = nx.maximum_flow_value(G, 'S', 'T'); res['trivial_cut'] = len(srcs)
    return res

if __name__ == '__main__':
    n, w = int(sys.argv[1]), int(sys.argv[2]); maxk = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
    S = setup(n, w); P = pool(n, w)
    P.sort(key=lambda c: len(c[1])); out = []
    for name, g, o in P[:limit]:
        r = analyse(n, w, name, g, o, S, maxk); out.append(r)
        print(json.dumps({k: v for k, v in r.items() if k != 'sep_wires'}), flush=True)
    json.dump(out, open(os.path.join(HERE, f'index_hold_{n}_{w}.json'), 'w'))
