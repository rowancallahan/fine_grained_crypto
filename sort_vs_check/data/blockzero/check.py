"""Independent checker.  Input: JSON {nx, ny, gates:[[op,a,b],...]}; wire 0 = constant false,
wires 1..ny = y, ny+1..ny+nx = x, then gates in order.  op: 'xor' or 'andIJ' = (a^I)&(b^J).
Truth tables are computed row by row with plain Python lists (no shared code with mask.py)."""
import json, sys, itertools
d = json.load(open(sys.argv[1])); nx, ny, gates = d['nx'], d['ny'], d['gates']
V = nx + ny
rows = list(itertools.product((0, 1), repeat=V))      # row = (y_1..y_ny, x_1..x_nx)
cols = [tuple(0 for _ in rows)] + [tuple(r[i] for r in rows) for i in range(V)]
for op, a, b in gates:
    assert a < len(cols) and b < len(cols)
    A, B = cols[a], cols[b]
    if op == 'xor': cols.append(tuple(p ^ q for p, q in zip(A, B)))
    else:
        i, j = int(op[3]), int(op[4]); cols.append(tuple((p ^ i) & (q ^ j) for p, q in zip(A, B)))
def norm(c): return tuple(1 - v for v in c) if c[0] else c
def classes(cs, nvars_cols):
    triv = {norm(c) for c in nvars_cols}
    return {norm(c) for c in cs} - triv
S = cols[1 + V:]
NS = len(classes(S, cols[:1 + V]))
zero = [k for k, r in enumerate(rows) if all(v == 0 for v in r[ny:])]
def res(c): return tuple(c[k] for k in zero)
N0 = len(classes([res(c) for c in S], [res(c) for c in cols[:1 + ny]]))
have = set(cols)
for k in range(1, nx + 1):
    t = tuple(1 if sum(r[ny:]) >= k else 0 for r in rows)
    assert t in have, k
print("vars x=%d y=%d, |S|=%d, all %d thresholds of x are wires, N(S)=%d, N(S|x:=0)=%d, loss=%d, 3n-3=%d"
      % (nx, ny, len(set(S)), nx, NS, N0, NS - N0, 3 * nx - 3))
