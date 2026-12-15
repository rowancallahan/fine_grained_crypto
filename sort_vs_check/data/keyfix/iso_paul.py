"""ISOLATION + Paul substitution.  After iota (tops fixed), greedily substitute each low bit x of key k by the best h in
{0,1} u {classes (and literals) of the original circuit that are STRUCTURALLY not reachable from any low bit of key k}
(sound: x is irrelevant to the residual sorter; image family stays SL and contains the (n-1,w-1) sorter).
Reports ordinary kill of the composite  comp_h = iota o (L := h)  and of comp_0 (all constants), vs 4w+4n-10.
usage: python3 iso_paul.py fam.json [...]"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from isolation import load
from verify_sl import checks, restricted, canon

def run(path):
    c = load(path); n, w = c['n'], c['w']; R = checks(c); V = R['V']
    G = c['gates']; res = {}
    for k in range(n):
        for side in (0, 1):
            fixed = {i * w: (side if i == k else 1 - side) for i in range(n)}
            keep = [a for a in range(1 << V) if all(((a >> v) & 1) == b for v, b in fixed.items())]
            S2 = len(keep); F2 = (1 << S2) - 1
            rt = lambda t: sum(((t >> a) & 1) << i for i, a in enumerate(keep))
            vt = [rt(R['var'][v]) for v in range(V)]
            L = [k * w + j for j in range(1, w)]
            # structural reachability from L
            reach = set(L)
            for t, (op, a, b) in enumerate(G):
                if a in reach or b in reach: reach.add(V + t)
            free_other = [v for v in range(V) if v not in fixed and v not in L]
            def evalN(sub):          # sub: {var: table}
                wt = [0 if v in fixed and False else None for v in range(V)]
                wt = []
                for v in range(V): wt.append(sub[v] if v in sub else (F2 if (v in fixed and fixed[v]) else (0 if v in fixed else vt[v])))
                for (op, a, b) in G:
                    A = 0 if a == -1 else wt[a]; B = 0 if b == -1 else wt[b]; r = 0
                    for (p, q), f in zip(((0,0),(0,1),(1,0),(1,1)), op):
                        if f: r |= (A if p else A ^ F2) & (B if q else B ^ F2)
                    wt.append(r)
                triv = {0} | {canon(wt[v], S2, F2) for v in range(V) if v not in fixed and v not in sub}
                return len({canon(t, S2, F2) for t in wt[V:]} - triv), wt
            base = {}
            N0, wt0 = evalN({})                     # iota only
            sub0 = {x: 0 for x in L}; Nc0, _ = evalN(sub0)
            sub = {}; cur = N0
            cand_idx = [v for v in range(V) if v not in reach and v not in fixed] + [V + t for t in range(len(G)) if (V + t) not in reach]
            seen = {0: 0, F2: F2}
            cands = {0: 0, F2: F2}
            for x in cand_idx:
                t = wt0[x]
                if canon(t, S2, F2) not in {canon(u, S2, F2) for u in cands}: cands[t] = t
            for x in L:
                best = None
                for h in cands:
                    cc = dict(sub); cc[x] = h
                    # unsubstituted later L vars remain free
                    Nn, _ = evalN(cc)
                    if best is None or Nn < best[0]: best = (Nn, h)
                sub[x] = best[1]; cur = best[0]
            res[(k, side)] = (R['N'] - N0, R['N'] - Nc0, R['N'] - cur)
    return n, w, R['N'], res

if __name__ == '__main__':
    for p in sys.argv[1:]:
        n, w, N, res = run(p)
        print(f"{os.path.basename(p)} (n,w)=({n},{w}) N={N} target 4w+4n-10={4*w+4*n-10}  per (k,side): iota | iota+L:=0 | iota+L:=best h")
        for ks, v in res.items(): print("  ", ks, v)
