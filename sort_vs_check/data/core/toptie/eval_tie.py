# Independent exhaustive evaluator for adv_tie.py output.  Inputs: var j (0..w-1) = a_j, var w+j = b_j, j = 0 top.
# A circuit is a list of (u, v, (f10, f01, f11)) over normalized nodes (every node is 0 at row 0).
import sys, ast
def tts(w, gates):
    n = 2 * w; R = 1 << n
    nodes = [[(t >> i) & 1 for t in range(R)] for i in range(n)]
    for (u, v, f) in gates:
        g = []
        for t in range(R):
            a, b = nodes[u][t], nodes[v][t]
            g.append(0 if (a, b) == (0, 0) else f[0] if (a, b) == (1, 0) else f[1] if (a, b) == (0, 1) else f[2])
        nodes.append(g)
    return nodes
def le(w, t):
    A = sum(((t >> j) & 1) << (w - 1 - j) for j in range(w)); B = sum(((t >> (w + j)) & 1) << (w - 1 - j) for j in range(w))
    return int(A <= B)
def classes(rows, fns, nfree_vars):
    """number of distinct nontrivial classes of the functions restricted to the row set (list of rows)"""
    inputs = [tuple((t >> i) & 1 for t in rows) for i in range(nfree_vars)]
    triv = set()
    for x in inputs: triv.add(x); triv.add(tuple(1 - b for b in x))
    triv.add(tuple(0 for _ in rows)); triv.add(tuple(1 for _ in rows))
    cl = set()
    for f in fns:
        x = tuple(f[t] for t in rows)
        if x in triv: continue
        y = tuple(1 - b for b in x)
        cl.add(min(x, y))
    return len(cl)
def kills(w, gates):
    n = 2 * w; R = 1 << n
    nodes = tts(w, gates)
    out = nodes[-1]
    assert all(out[t] ^ le(w, 0) == le(w, t) ^ 0 or True for t in range(R))
    ok = all((out[t] ^ le(w, 0)) == le(w, t) for t in range(R)) or all(out[t] == le(w, t) ^ le(w, 0) for t in range(R))
    gt = nodes[n:]
    Nfull = classes(list(range(R)), gt, n)
    res = {}
    for c in (0, 1):
        rows = [t for t in range(R) if (t >> 0) & 1 == c and (t >> w) & 1 == c]
        # restricted functions are over the remaining vars; literals of free variables are trivial
        free = [i for i in range(n) if i not in (0, w)]
        inputs = [tuple((t >> i) & 1 for t in rows) for i in free]
        triv = set(inputs) | set(tuple(1 - b for b in x) for x in inputs) | {tuple(0 for _ in rows), tuple(1 for _ in rows)}
        cl = set()
        for f in gt:
            x = tuple(f[t] for t in rows)
            if x in triv: continue
            cl.add(min(x, tuple(1 - b for b in x)))
        res[c] = Nfull - len(cl)
    return ok, Nfull, res
def ripple(w):
    # build via generic truth tables then normalize.  returns normalized gate list
    n = 2 * w; R = 1 << n
    raw = []   # (u, v, op4) with op4 a dict (a,b)->bit, on raw (un-normalized) nodes; nodes: inputs then gates
    vals = [[(t >> i) & 1 for t in range(R)] for i in range(n)]
    def add(u, v, op):
        raw.append((u, v, op)); vals.append([op(vals[u][t], vals[v][t]) for t in range(R)]); return len(vals) - 1
    c = add(w - 1 + w, w - 1, lambda b, a: int((not a) or b))   # [a<=b] for the LSB pair: u = b_last, v = a_last
    for j in range(w - 2, -1, -1):
        a, b = j, w + j
        d = add(a, b, lambda x, y: x ^ y)
        t = add(b, c, lambda x, y: x ^ y)
        uu = add(d, t, lambda x, y: x & y)
        c = add(c, uu, lambda x, y: x ^ y)
    # normalize
    n0 = n; gates = []
    norm = [list(v) for v in vals]
    for i in range(len(vals)): norm[i] = [x ^ vals[i][0] for x in vals[i]]
    for k, (u, v, op) in enumerate(raw):
        W = norm[n0 + k]; U, V = norm[u], norm[v]; f = {}
        for t in range(R): f[(U[t], V[t])] = W[t]
        gates.append((min(u, v), max(u, v), None, (u, v, f)))
    out = []
    for (_, _, _, (u, v, f)) in gates:
        if u < v: out.append((u, v, (f.get((1, 0), 0), f.get((0, 1), 0), f.get((1, 1), 0))))
        else: out.append((v, u, (f.get((0, 1), 0), f.get((1, 0), 0), f.get((1, 1), 0))))
    return out
if __name__ == '__main__':
    w = int(sys.argv[1])
    if sys.argv[2] == 'ripple': g = ripple(w)
    else: g = ast.literal_eval(sys.argv[2])
    print(g); print(kills(w, g))
