"""Key-fixing loss for sorter circuits (class counting, up to complement).
Circuit: dict n, w, gates=[(op4, a, b)], outputs (list of n*w wires, key-major, MSB first).
Wires 0..V-1 = inputs, variable i*w+j = bit j (0 = MSB) of key i.  op4 = (f00,f01,f10,f11)."""
import numpy as np, itertools, sys, json

def inputs(n, w):
    V = n * w; idx = np.arange(1 << V, dtype=np.int64)
    # variable v = bit (V-1-v) of the index  (so key 0 MSB is the top bit)
    return [((idx >> (V - 1 - v)) & 1).astype(np.uint8) for v in range(V)]

def evaluate(c):
    X = inputs(c['n'], c['w']); cols = list(X)
    for op, a, b in c['gates']:
        Z = np.zeros_like(X[0]); A = Z if a == -1 else cols[a]; B = Z if b == -1 else cols[b]; t = np.zeros_like(A)
        for k, (p, q) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
            if op[k]: t |= ((A == p) & (B == q)).astype(np.uint8)
        cols.append(t)
    return cols

def sort_ok(c, cols):
    n, w = c['n'], c['w']; V = n * w
    idx = np.arange(1 << V, dtype=np.int64)
    keys = np.stack([(idx >> ((n - 1 - i) * w)) & ((1 << w) - 1) for i in range(n)])
    keys.sort(axis=0)
    for i in range(n):
        for j in range(w):
            want = ((keys[i] >> (w - 1 - j)) & 1).astype(np.uint8)
            if not np.array_equal(cols[c['outputs'][i * w + j]], want): return False
    return True

def norm(t):
    return (t ^ 1).tobytes() if t[0] else t.tobytes()

def nclasses(gcols, triv):
    return len({norm(t) for t in gcols} - triv)

def trivset(cols_in):
    s = {norm(np.zeros_like(cols_in[0]))} if len(cols_in) else set()
    for t in cols_in: s.add(norm(t))
    return s

def restrict_mask(n, w, fixed):
    """fixed: dict var -> bit. returns boolean selector over inputs."""
    X = inputs(n, w); sel = np.ones(1 << (n * w), dtype=bool)
    for v, b in fixed.items(): sel &= (X[v] == b)
    return sel

def loss(c, cols, fixed):
    n, w = c['n'], c['w']; V = n * w
    G = cols[V:]
    N0 = nclasses(G, trivset(cols[:V]))
    sel = restrict_mask(n, w, fixed)
    free = [cols[v][sel] for v in range(V) if v not in fixed]
    if not free: return N0, 0
    N1 = nclasses([g[sel] for g in G], trivset(free))
    return N0, N1

def keyfix(c, cols, k, val):
    w = c['w']
    return {k * w + j: (val >> (w - 1 - j)) & 1 for j in range(w)}

# ---------- constructions ----------
AND = (0, 0, 0, 1); OR = (0, 1, 1, 1); XOR = (0, 1, 1, 0)
class B:
    def __init__(s, n, w): s.n, s.w, s.g = n, w, []
    def add(s, op, a, b): s.g.append((op, a, b)); return s.n * s.w + len(s.g) - 1

def comparator(bd, A, Bk):
    """A, Bk: lists of wires MSB first. returns (min, max). 7w-2 gates (w=1: AND/OR)."""
    w = len(A)
    if w == 1: return [bd.add(AND, A[0], Bk[0])], [bd.add(OR, A[0], Bk[0])]
    t = [bd.add(XOR, A[j], Bk[j]) for j in range(w)]
    gt = bd.add((0, 0, 1, 0), A[w - 1], Bk[w - 1])          # a & ~b
    for j in range(w - 2, -1, -1):
        u = bd.add(XOR, A[j], gt); v = bd.add(AND, u, t[j]); gt = bd.add(XOR, v, gt)
    p = [bd.add(AND, gt, t[j]) for j in range(w)]
    return [bd.add(XOR, A[j], p[j]) for j in range(w)], [bd.add(XOR, Bk[j], p[j]) for j in range(w)]

NETS = {2: [(0, 1)], 3: [(0, 1), (1, 2), (0, 1)], 4: [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)],
        5: [(0, 1), (3, 4), (2, 4), (2, 3), (1, 4), (0, 3), (0, 2), (1, 3), (1, 2)]}
def network_sorter(n, w, net=None):
    bd = B(n, w); K = [[i * w + j for j in range(w)] for i in range(n)]
    for a, b in (net or NETS[n]):
        K[a], K[b] = comparator(bd, K[a], K[b])
    return {'n': n, 'w': w, 'gates': bd.g, 'outputs': [x for k in K for x in k]}

def report(c, name):
    cols = evaluate(c); assert sort_ok(c, cols), name
    n, w = c['n'], c['w']; rows = []
    for k in range(n):
        for val in (0, (1 << w) - 1):
            N0, N1 = loss(c, cols, keyfix(c, cols, k, val)); rows.append((k, val, N0 - N1))
    N0 = loss(c, cols, {})[0]
    best = max(r[2] for r in rows)
    print(f"{name}: n={n} w={w} gates={len(c['gates'])} N={N0} losses(key,val,loss)={rows} max={best}")
    return rows

if __name__ == '__main__':
    for n, w in [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (4, 3), (3, 4)]:
        report(network_sorter(n, w), 'net')
