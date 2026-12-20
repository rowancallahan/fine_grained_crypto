"""Per-level counts and multi-level overlap for stored sorter circuits.
Levels j = 0 (bottom) .. w-1 (top).  psi_j = all bits at levels < j set to 0 (an atom substitution).
M_j = distinct nontrivial classes (up to complement) among {f o psi_j : f in S} that depend on level j.
m(f) = #{ j : f o psi_j depends on level j }.  Overlap = sum_f max(m(f) - 1, 0) over the classes of S.
Inequality (holds by counting): N(S) >= sum_j |M_j| - Overlap.
usage: python3 level_overlap.py files...
"""
import sys, json
def load(p):
    try: c = json.load(open(p))
    except Exception: return None
    if not isinstance(c, dict) or 'gates' not in c or c.get('n') is None or c.get('w') is None: return None
    gs = []
    for g in c['gates']:
        if not (isinstance(g, list) and len(g) == 3): return None
        if isinstance(g[0], list): op, a, b = g
        elif isinstance(g[2], list): a, b, op = g
        else: return None
        gs.append((tuple(op), a, b))
    return c['n'], c['w'], gs
def run(p):
    r = load(p)
    if r is None: return None
    n, w, gs = r
    V = n * w; P = 1 << V; MASK = (1 << P) - 1
    X = [sum(((x >> v) & 1) << x for x in range(P)) for v in range(V)]
    vals = list(X)
    for op, a, b in gs:
        u = 0 if a == -1 else vals[a]; v = 0 if b == -1 else vals[b]; f = 0
        for x in range(P): f |= op[2 * ((u >> x) & 1) + ((v >> x) & 1)] << x
        vals.append(f)
    norm = lambda t: t ^ MASK if t & 1 else t
    trivs = {0} | {norm(t) for t in X}
    fam = sorted({norm(f) for f in vals[V:] if norm(f) not in trivs})
    def level_bits(j): return [k * w + (w - 1 - j) for k in range(n)]
    def dep(f, bits): return any(((f >> x) & 1) != ((f >> (x ^ (1 << l))) & 1) for l in bits for x in range(P))
    def zero_below(f, j):
        lowmask = sum(1 << b for jj in range(j) for b in level_bits(jj))
        out = 0
        for x in range(P): out |= ((f >> (x & ~lowmask)) & 1) << x
        return out
    M = []; m = {f: 0 for f in fam}
    for j in range(w):
        imgs = set()
        for f in fam:
            g = norm(zero_below(f, j))
            if g in trivs: continue
            if dep(g, level_bits(j)):
                imgs.add(g); m[f] += 1
        M.append(len(imgs))
    overlap = sum(max(v - 1, 0) for v in m.values())
    multi = sum(1 for v in m.values() if v > 1)
    return n, w, len(fam), M, overlap, multi
if __name__ == '__main__':
    for p in sys.argv[1:]:
        r = run(p)
        if r is None: continue
        n, w, N, M, ov, multi = r
        print(f"{p}\tn={n} w={w} N={N}\tM_j(bottom..top)={M} sum={sum(M)} overlap={ov} (multi-level classes {multi})\tcheck N >= sum-overlap: {N >= sum(M) - ov}")
