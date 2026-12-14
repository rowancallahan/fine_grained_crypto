"""Independent checker for the masked sorter.  JSON {nx=n, ny=n*(w-1), w, gates, outputs}.
Wire 0 = const false; wires 1..ny: wire 1+i*(w-1)+j = bit j+1 (below the top bit) of key i;
wires ny+1+i = top bit of key i; then gates.  outputs[i*w+j] = wire of bit j of output key i."""
import json, sys, itertools
d = json.load(open(sys.argv[1])); n, ny, w, gates, outs = d['nx'], d['ny'], d['w'], d['gates'], d['outputs']
V = n + ny
rows = list(itertools.product((0, 1), repeat=V))
cols = [tuple(0 for _ in rows)] + [tuple(r[i] for r in rows) for i in range(V)]
for op, a, b in gates:
    assert a < len(cols) and b < len(cols)
    A, B = cols[a], cols[b]
    if op == 'xor': cols.append(tuple(p ^ q for p, q in zip(A, B)))
    else:
        i, j = int(op[3]), int(op[4]); cols.append(tuple((p ^ i) & (q ^ j) for p, q in zip(A, B)))
for k, r in enumerate(rows):
    keys = sorted((r[ny + i],) + tuple(r[i * (w - 1) + j] for j in range(w - 1)) for i in range(n))
    got = [tuple(cols[outs[i * w + j]][k] for j in range(w)) for i in range(n)]
    assert got == keys, (r, got, keys)
def norm(c): return tuple(1 - v for v in c) if c[0] else c
S = cols[1 + V:]
NS = len({norm(c) for c in S} - {norm(c) for c in cols[:1 + V]})
zero = [k for k, r in enumerate(rows) if all(v == 0 for v in r[ny:])]
def res(c): return tuple(c[k] for k in zero)
N0 = len({norm(res(c)) for c in S} - {norm(res(c)) for c in cols[:1 + ny]})
print("sorter n=%d w=%d verified on all %d inputs; gates=%d N(S)=%d N(S|top bits:=0)=%d loss=%d; 2n=%d, 3n-3=%d"
      % (n, w, len(rows), len(gates), NS, N0, NS - N0, 2 * n, 3 * n - 3))
