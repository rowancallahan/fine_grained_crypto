"""rankc_second: second-derivative (ANF) test rank of the sorting outputs.
For layer j: P_j = projection of ANF onto monomials with |m|>=2 meeting layer j (= tests d_u d_v f, u in layer j).
Reports D_out (all monomials |m|>=2), rank P_j on span(outputs), the kernel dimension, and rank of
span(O) after restriction Z(j,c) (drop = D_out - that)."""
import numpy as np, sys, itertools
def anf(t, m):
    a = t.copy()
    for i in range(m):
        a = a.reshape(-1, 2, 1 << i); a[:, 1, :] ^= a[:, 0, :]; a = a.reshape(-1)
    return a
def rank(rows):
    basis = {}
    for v in rows:
        while v:
            h = v.bit_length(); b = basis.get(h)
            if b is None: basis[h] = v; break
            v ^= b
    return len(basis)
def toint(a): return int.from_bytes(np.packbits(a).tobytes(), 'big')
def run(n, w):
    V = n*w; idx = np.arange(1 << V)
    keys = np.stack([(idx >> ((n-1-i)*w)) & ((1<<w)-1) for i in range(n)]); keys.sort(axis=0)
    # var v = i*w+j ; MSB-first index: var v is bit (V-1-v) of idx; ANF array index bit (V-1-v)
    pc = np.array([bin(x).count('1') for x in range(1 << V)], dtype=np.int8) if V <= 16 else None
    outs = [anf(((keys[i] >> (w-1-j)) & 1).astype(np.uint8), V) for i in range(n) for j in range(w)]
    high = pc >= 2
    D = rank([toint(o*high) for o in outs])
    res = []
    for j in range(w):
        mask = 0
        for i in range(n): mask |= 1 << (V-1-(i*w+j))
        meet = (idx & mask) != 0
        Pj = rank([toint(o*(high & meet)) for o in outs])
        # restriction: monomials not meeting layer j after setting layer j=0 equals ANF coefficients with no layer-j var
        # (c=0); c=1 : fold
        rr = []
        for c in (0, 1):
            rows = []
            for o in outs:
                if c == 0: r = o*(high & ~meet)
                else:
                    # f|_{layer j =1}: coefficient of m (no layer j) = sum over subsets s of layer j vars of coef(m|s)
                    r = np.zeros(1 << V, dtype=np.uint8)
                    for s in range(1 << n):
                        sm = 0
                        for i in range(n):
                            if (s >> i) & 1: sm |= 1 << (V-1-(i*w+j))
                        r[~meet] ^= o[(idx | sm)[~meet]]
                    r = r*(high & ~meet)
                rows.append(toint(r))
            rr.append(D - rank(rows))
        res.append((j, Pj, rr))
    return D, res
if __name__=='__main__':
    for n, w in [(2,2),(2,3),(2,4),(2,5),(2,6),(3,2),(3,3),(3,4),(4,2),(4,3)]:
        D, res = run(n, w)
        print(f"n={n} w={w} D_out={D}(=(n-1)w={(n-1)*w}) 4n-6={4*n-6} | per layer j: (rank P_j, drop c=0, drop c=1)", [(j, p, *r) for j, p, r in res], flush=True)
