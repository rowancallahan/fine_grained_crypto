"""Cancellation gates per level in stored sorter circuits.
Level j (j = 1..w-1): L_j = the lowest j bits of every key.  A gate is a cancellation gate at level j
if it does not depend (semantically) on L_j but one of its gate inputs does.  A circuit with no
cancellation gate at any level is level-separable (`FullSep` in LevelSep.lean, with T = the
L-independent gates in circuit order).  Positive counts are circuit-level: another derivation of
the same family might avoid them.
Formats: gate [op4, a, b] or [a, b, op4]; inputs 0..n*w-1 (var = key*w + bit, bit 0 = top),
gates numbered from n*w, wire -1 = constant 0.
usage: python3 cancel_count.py files...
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
    V = n * w; P = 1 << V; M = (1 << P) - 1
    X = [sum(((x >> v) & 1) << x for x in range(P)) for v in range(V)]
    vals = list(X)
    def val(i): return 0 if i == -1 else vals[i]
    for op, a, b in gs:
        u, v = val(a), val(b); f = 0
        for x in range(P): f |= op[2 * ((u >> x) & 1) + ((v >> x) & 1)] << x
        vals.append(f)
    def dep(f, L):
        return any(((f >> x) & 1) != ((f >> (x ^ (1 << l))) & 1) for l in L for x in range(P))
    out = []
    for j in range(1, w):
        L = [k * w + bit for k in range(n) for bit in range(w - j, w)]
        D = [dep(vals[V + k], L) for k in range(len(gs))]
        depw = lambda i: (i >= V and D[i - V]) or (0 <= i < V and i in L)
        cnt = sum(1 for k, (op, a, b) in enumerate(gs) if not D[k] and ((a >= V and D[a - V]) or (b >= V and D[b - V])))
        out.append(cnt)
    return n, w, len(gs), out
if __name__ == '__main__':
    for p in sys.argv[1:]:
        r = run(p)
        if r is None: continue
        n, w, s, out = r
        print(f"{p}\tn={n} w={w} gates={s}\tcancellation gates at levels 1..{w-1}: {out}")
