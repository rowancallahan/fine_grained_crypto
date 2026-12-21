"""Two-key sorter with Astra's masked readers at one interior pair j (key-major layout, bit 0 = MSB).
Above j: MSB-first prefix signals T (= prefix differs), G (= prefix a > b). Below j: LSB-first carry
L (= suffix a > b). At j: x = a^G, y = b^T, A = x^y, M = L ^ (A & (x^L)), D = G ^ (M & ~T) = [a > b].
Swap with D everywhere (A & D at pair j). Usage: masked.py M J OUT -> verified circuit JSON."""
import sys, json
sys.path.insert(0, '../machine')
from circ import Circ, simplify, verify
m, j, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
assert 1 <= j <= m - 2
c = Circ(2 * m); A_ = list(range(m)); B_ = list(range(m, 2 * m))
E = {}
T = c.XOR(A_[0], B_[0]); E[0] = T; G = c.ANDN(A_[0], B_[0])
for i in range(1, j):
    e = c.XOR(A_[i], B_[i]); E[i] = e
    h = c.ANDN(c.ANDN(A_[i], B_[i]), T)
    G = c.XOR(G, h); T = c.OR(T, e)
L = c.ANDN(A_[m - 1], B_[m - 1])
for i in range(m - 2, j, -1):
    e = c.XOR(A_[i], B_[i]); E[i] = e
    L = c.XOR(L, c.AND(e, c.XOR(L, A_[i])))
x = c.XOR(A_[j], G); y = c.XOR(B_[j], T); Aj = c.XOR(x, y)
M = c.XOR(L, c.AND(Aj, c.XOR(x, L)))
D = c.XOR(G, c.ANDN(M, T))
outs = [None] * (2 * m)
for i in range(m):
    if i == j: s = c.AND(Aj, D)
    else:
        if i not in E: E[i] = c.XOR(A_[i], B_[i])
        s = c.AND(E[i], D)
    outs[i] = c.XOR(A_[i], s); outs[m + i] = c.XOR(B_[i], s)
c.outputs = outs
d = simplify(c); verify(d, 'sort', 2, m)
mp = {k * m + l: 2 * l + k for k in range(2) for l in range(m)}
gs = [[mp.get(a, a) if a < 2 * m else a, mp.get(b, b) if b < 2 * m else b, t[0] + 2 * t[1] + 4 * t[2] + 8 * t[3]] for a, b, t in d.gates]
json.dump({'n': 2 * m, 'w': m, 'circuits': [gs], 'names': [f'masked_m{m}_j{j}']}, open(out, 'w'))
print(m, j, 'size', d.size)
