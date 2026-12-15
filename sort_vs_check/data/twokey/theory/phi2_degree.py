"""phi2_degree: (a) ANF degrees of the sorter output bits.  Output (i,j) = bit j (0=MSB) of the i-th smallest key.  Prints per (n,w): deg table [i][j], max degree d,
per-layer max degree, #monomials, and the Schnorr-type bound N_AND >= d-1.  usage: python3 phi2_degree.py"""
import numpy as np, itertools, sys
def anf(t, m):
    a = t.copy()
    for i in range(m):
        a = a.reshape(-1, 2, 1 << i); a[:, 1, :] ^= a[:, 0, :]; a = a.reshape(-1)
    return a
def degs(n, w):
    V = n * w; idx = np.arange(1 << V, dtype=np.int64)
    keys = np.stack([(idx >> ((n - 1 - i) * w)) & ((1 << w) - 1) for i in range(n)]); keys.sort(axis=0)
    pc = np.array([bin(x).count('1') for x in range(1 << 0)]) if False else None
    pop = np.zeros(1 << V, dtype=np.int8)
    for b in range(V): pop += ((idx >> b) & 1).astype(np.int8)
    table = []; nm = []
    for i in range(n):
        row = []; rn = []
        for j in range(w):
            t = ((keys[i] >> (w - 1 - j)) & 1).astype(np.uint8); a = anf(t, V)
            row.append(int(pop[a == 1].max()) if a.any() else 0); rn.append(int(a.sum()))
        table.append(row); nm.append(rn)
    return table, nm
for n, w in [(2, k) for k in range(1, 7)] + [(3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (5, 1), (5, 2)]:
    if n * w > 12 and (n, w) != (5, 2): continue
    tb, nm = degs(n, w)
    d = max(max(r) for r in tb); lay = [max(tb[i][j] for i in range(n)) for j in range(w)]
    print(f"n={n} w={w}: max deg d={d} (AND >= d-1 = {d-1}; n*w={n*w}, (5n-6)w-1={(5*n-6)*w-1}, best N known: see phi.md)  per-layer max deg {lay}  per-key rows {tb}  monomials max {max(max(r) for r in nm)}", flush=True)
