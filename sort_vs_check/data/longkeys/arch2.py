"""Alternative two-key sorter architectures; prints size per m and writes circuits arch_<name>_<m>.json."""
import sys, json
sys.path.insert(0, '../machine')
from circ import Circ, simplify, verify
def lsb_cmp(c, A, B, m):          # r = [a <= b], LSB first, carry via d
    r = c.LE(A[m-1], B[m-1]); D = {}
    for j in range(m - 2, -1, -1):
        d = c.XOR(A[j], B[j]); D[j] = d
        r = c.XOR(r, c.AND(d, c.XOR(r, B[j])))   # d ? b : r
    return r, D
def msb_cmp(c, A, B, m):          # MSB first: eq, lt states
    d = c.XOR(A[0], B[0]); eq = c.gate(d, d, [1, 1, 0, 0]); lt = c.gate(A[0], B[0], [0, 1, 0, 0])
    D = {0: d}
    for j in range(1, m):
        d = c.XOR(A[j], B[j]); D[j] = d
        t = c.gate(A[j], B[j], [0, 1, 0, 0])
        lt = c.OR(lt, c.AND(eq, t))
        if j < m - 1: eq = c.ANDN(eq, d)
    le = c.gate(lt, eq, [0, 1, 1, 1])   # lt or eq(prefix through m-2) and not(a>b at last)... recomputed below
    return lt, D
def build(name, m):
    c = Circ(2 * m); A = list(range(m)); B = list(range(m, 2 * m))
    if name == 'lsb_xorswap':
        s, D = lsb_cmp(c, A, B, m); outs = [None] * (2 * m)
        for j in range(m):
            d = D.get(j) or c.XOR(A[j], B[j]); e = c.ANDN(d, s)
            outs[j] = c.XOR(A[j], e); outs[m + j] = c.XOR(B[j], e)
    elif name == 'lsb_muxswap':       # min = s ? a : b by 3-gate mux, max = a^b^min
        s, D = lsb_cmp(c, A, B, m); outs = [None] * (2 * m)
        for j in range(m):
            mn = c.OR(c.AND(s, A[j]), c.ANDN(B[j], s))
            outs[j] = mn; outs[m + j] = c.XOR(c.XOR(A[j], B[j]), mn)
    elif name == 'msb_xorswap':       # lt = [a < b] MSB first; swap when not lt and not eq -> use gt instead
        lt, D = msb_cmp(c, B, A, m)   # lt here = [b < a]
        outs = [None] * (2 * m)
        for j in range(m):
            e = c.AND(D[j], lt)
            outs[j] = c.XOR(A[j], e); outs[m + j] = c.XOR(B[j], e)
    c.outputs = outs
    d = simplify(c); verify(d, 'sort', 2, m)
    return d
for name in ('lsb_xorswap', 'lsb_muxswap', 'msb_xorswap'):
    sz = {}
    for m in (2, 3, 4, 5, 6, 7, 8, 16, 32, 64):
        d = build(name, m); sz[m] = d.size
        json.dump(d.to_json('sort', 2, m), open(f'arch_{name}_{m}.json', 'w'))
    print(name, sz, 'slope(32->64)', (sz[64] - sz[32]) / 32, 'const', sz[64] - 64 * (sz[64] - sz[32]) // 32)
