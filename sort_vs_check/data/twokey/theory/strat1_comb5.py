"""strat1_comb5 (with PURITY rule): refined pointwise model.  XOR edge (a,b) charges only the LATER endpoint (in computation order) on BOTH sides (it dies on both), meet edges charge both non-X endpoints on side 1,
join edges both non-X endpoints on side 0 (AND/OR-type: both inputs are constant on the active side).  Computation order: output positions given by perm; each U vertex has a time slot t_u in 0..n
(computed before the output at perm position t_u, after the earlier ones; ties by index).  Edge i (at position k) needs t_u <= k for U endpoints and pos(j) < k for X endpoints thr_j.
Decision: is there a structure with cost <= B ?   usage: strat1_comb5.py n B"""
import itertools, sys
from strat1_comb3 import feas
def run(n, B, part=0, nparts=1):
    for pi, perm in enumerate(itertools.permutations(range(1, n + 1))):
        if pi % nparts != part: continue
        pos = {l: k for k, l in enumerate(perm)}
        for u in range(1, B + 1):
            verts = list(range(u + n))
            for times in itertools.product(range(n), repeat=u):
                def key(v):
                    if v < u: return (times[v], v)
                    return (pos[v - u + 1] + 0.5, v)
                def choices(i):
                    out = []; k = pos[i]
                    for ty, eps in (('m', 0), ('j', 0), ('x', 0), ('x', 1)):
                        for a, b in itertools.combinations(verts, 2):
                            if a >= u and b >= u: continue
                            ok = True
                            for v in (a, b):
                                if v < u:
                                    if times[v] > k: ok = False
                                else:
                                    j = v - u + 1
                                    if j == i or pos[j] >= k: ok = False
                            if ok: out.append((i, ty, eps, a, b))
                    return out
                ch = {i: choices(i) for i in range(1, n + 1)}
                def cost(edges):
                    U1 = set(); U0 = set()
                    # purity: U vertices joined by xor edges to an X vertex (directly or through U vertices) are functions of the tops alone
                    adj = {}
                    for (i, ty, eps, a, b) in edges:
                        if ty == 'x': adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
                    seen = set(v for v in adj if v >= u); stack = list(seen)
                    while stack:
                        x = stack.pop()
                        for y in adj.get(x, []):
                            if y not in seen: seen.add(y); stack.append(y)
                    for v in seen:
                        if v < u: U1.add(v); U0.add(v)
                    for (i, ty, eps, a, b) in edges:
                        if ty == 'x':
                            l = a if key(a) > key(b) else b
                            if l < u: U1.add(l); U0.add(l)
                        else:
                            for v in (a, b):
                                if v < u: (U1 if ty == 'm' else U0).add(v)
                    return len(U1) + len(U0)
                def rec(kk, edges):
                    if kk == n: return list(edges)
                    i = perm[kk]
                    for e in ch[i]:
                        edges.append(e)
                        if cost(edges) <= B and feas(n, u, edges):
                            r = rec(kk + 1, edges)
                            if r: return r
                        edges.pop()
                    return None
                r = rec(0, [])
                if r: return (perm, u, times, r)
    return None
if __name__ == '__main__':
    n, B = int(sys.argv[1]), int(sys.argv[2]); part, nparts = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1)
    print('n', n, 'B', B, 'part', part, nparts, run(n, B, part, nparts), flush=True)
