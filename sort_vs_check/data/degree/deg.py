import itertools

def anf_degree(tt, nv):
    # tt: list of 0/1 of length 2^nv; Mobius transform over GF(2)
    f = tt[:]
    for i in range(nv):
        b = 1 << i
        for m in range(1 << nv):
            if m & b:
                f[m] ^= f[m ^ b]
    return max((bin(m).count("1") for m in range(1 << nv) if f[m]), default=0)

def run(n, w):
    nv = n * w
    N = 1 << nv
    # tables[k][j] = truth table of output bit j of k-th smallest key
    tables = [[[0] * N for _ in range(w)] for _ in range(n)]
    for x in range(N):
        keys = []
        for i in range(n):
            val = 0
            for j in range(w):
                bit = (x >> (i * w + j)) & 1       # key i bit j = var i*w+j, j=0 MSB
                val |= bit << (w - 1 - j)
            keys.append(val)
        keys.sort()
        for k in range(n):
            for j in range(w):
                tables[k][j][x] = (keys[k] >> (w - 1 - j)) & 1
    deg = [[anf_degree(tables[k][j], nv) for j in range(w)] for k in range(n)]
    return deg

cases = [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(4,1),(4,2),(4,3)]
all_ok = True
for n, w in cases:
    deg = run(n, w)
    mx = max(max(r) for r in deg)
    target = (n - 1) * w + 1
    ok = mx == target
    all_ok &= ok
    print(f"(n,w)=({n},{w})  vars={n*w}  max={mx}  (n-1)*w+1={target}  {'OK' if ok else 'MISMATCH'}")
    print("  rows k=0..n-1, cols j=0..w-1 (j=0 MSB):")
    for k in range(n):
        print("   ", " ".join(f"{d:2d}" for d in deg[k]))
print("max == (n-1)*w+1 in every case:", all_ok)
