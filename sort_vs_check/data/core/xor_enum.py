"""Enumerate solutions of xor_read_sat.py MODE G and tabulate: N(T|t:=0), N(T|t:=1), t-reader types.
usage: xor_enum.py MODE G [cap]"""
import sys, os, collections
MODE, G = sys.argv[1], int(sys.argv[2]); cap = int(sys.argv[3]) if len(sys.argv) > 3 else 100000
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'xor_read_sat.py')).read().split('t0 = time.time()')[0]
sys.argv = ['xor_read_sat.py', MODE, str(G)]
exec(src)
def tts(gates):
    vals = [[(r >> (3 - i)) & 1 for r in range(16)] for i in range(4)]
    for x, (a, c), f in gates: vals.append([f[2 * vals[a][r] + vals[c][r]] for r in range(16)])
    return vals
def N(cols, rows):
    S = set()
    for col in cols:
        v = tuple(col[r] for r in rows)
        if v[0]: v = tuple(1 - z for z in v)
        if len(set(v)) == 1: continue
        lit = any(all(((rows_r >> (3 - i)) & 1) ^ b == v[k] for k, rows_r in enumerate(rows)) for i in range(4) for b in (0, 1))
        if lit: continue
        S.add(v)
    return len(S)
R0 = [r for r in range(16) if not (r >> 3) & 1]; R1 = [r for r in range(16) if (r >> 3) & 1]
s = Cadical153(bootstrap_with=cl); st = collections.Counter(); n = 0
while n < cap and s.solve():
    m = set(v for v in s.get_model() if v > 0); n += 1
    gates = []; block = []
    for g in range(G):
        x = NI + g; ac = [p for p in pairs[x] if V('s', x, *p) in m][0]
        f = [int(V('f', x, p, q) in m) for p in (0, 1) for q in (0, 1)]
        gates.append((x, ac, f)); block.append(-V('s', x, *ac))
        block += [(-V('f', x, p, q) if f[2 * p + q] else V('f', x, p, q)) for p in (0, 1) for q in (0, 1)]
    s.add_clause(block)
    cols = tts(gates)[NI:]
    full = list(range(16))
    rdr = tuple(sorted('xor' if f == [0, 1, 1, 0] else 'and' for x, ac, f in gates if 0 in ac))
    st[(N(cols, full), N(cols, R0), N(cols, R1), rdr)] += 1
print(MODE, G, 'solutions', n)
print('(N T, N T|t=0, N T|t=1, t-readers): count')
for k, v in sorted(st.items()): print(' ', k, v)
