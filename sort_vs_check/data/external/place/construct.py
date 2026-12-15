"""Explicit PLACE circuits (B2, gate count) verified exhaustively on all promise rows.
PLACE(2,w): 4w-2 (any encoding; s = rank bit of key 0).  PLACE(3,w), E3 advice c12,c13,c23: 12w-2 (3-swap network, top bit by AND/OR)."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from place import problem
AND, OR, XOR, ANDN = (0,0,0,1), (0,1,1,1), (0,1,1,0), (0,0,1,0)   # ANDN(a,b)=a&~b
class C:
    def __init__(s, N): s.N = N; s.g = []
    def gate(s, a, b, op): s.g.append((a, b, op)); return s.N + len(s.g) - 1
    def ev(s, x):
        v = [(x >> p) & 1 for p in range(s.N)]
        for a, b, op in s.g: v.append(op[2 * v[a] + v[b]])
        return v
def swap_bit(c, a, b, s):          # returns (a^t, b^t), t = s&(a^b)
    d = c.gate(a, b, XOR); t = c.gate(s, d, AND); return c.gate(a, t, XOR), c.gate(b, t, XOR)
def place2(w, enc='E3'):
    N, rows, T = problem(2, w, enc); c = C(N); s = 2 * w   # E1 advice bit 0 = rank of key0 = [x0>x1]; E2: P[0][1] is wire 2w+1
    if enc == 'E2': s = 2 * w + 1
    outs = [None] * (2 * w)
    for j in range(w - 1, -1, -1):  # j = LSB..MSB index; top bit = j=w-1
        a, b = j, w + j
        if j == w - 1: outs[j] = c.gate(a, b, AND); outs[w + j] = c.gate(a, b, OR)
        else: outs[j], outs[w + j] = swap_bit(c, a, b, s)
    return N, rows, T, c, outs
def place3_E3(w):
    N, rows, T = problem(3, w, 'E3'); c = C(N); c12, c13, c23 = 3 * w, 3 * w + 1, 3 * w + 2
    # s2 = [max(x1,x2) > x3] = c12 ? c13 : c23 ;  s3 = c13 & c23
    # s2 = (c12&c13) | (~c12&c23): c23&~c12 via ANDN(c23,c12)
    s2 = c.gate(c.gate(c12, c13, AND), c.gate(c23, c12, ANDN), OR); s3 = c.gate(c13, c23, AND)
    o = [None] * (3 * w)
    for j in range(w - 1, -1, -1):
        x1, x2, x3 = j, w + j, 2 * w + j
        if j == w - 1:
            y1 = c.gate(x1, x2, AND); y2 = c.gate(x1, x2, OR); z2 = c.gate(y2, x3, AND); z3 = c.gate(y2, x3, OR)
            o[j] = c.gate(y1, z2, AND); o[w + j] = c.gate(y1, z2, OR); o[2 * w + j] = z3
        else:
            y1, y2 = swap_bit(c, x1, x2, c12); z2, z3 = swap_bit(c, y2, x3, s2); o[j], o[w + j] = swap_bit(c, y1, z2, s3); o[2 * w + j] = z3
    return N, rows, T, c, o
def verify(N, rows, T, c, outs):
    for r, x in enumerate(rows):
        v = c.ev(x)
        for h, o in enumerate(outs):
            if v[o] != T[h][r]: return False
    return True
if __name__ == '__main__':
    for w in range(1, 6):
        for enc in ('E1', 'E2', 'E3'):
            N, rows, T, c, o = place2(w, enc); print(f'PLACE(2,{w}) {enc}: gates={len(c.g)} (4w-2={4*w-2}) ok={verify(N,rows,T,c,o)}')
    for w in range(1, 5):
        N, rows, T, c, o = place3_E3(w); print(f'PLACE(3,{w}) E3: gates={len(c.g)} (12w-2={12*w-2}; checker 8w-5={8*w-5}) ok={verify(N,rows,T,c,o)}')
