"""Exact synthesis of level-local gadgets of the 3-key comparator-network sorter.
Interface: carries r_k (LSB-first [x<=y] so far) and swap controls s_k = full [x<=y] of comparator k,
taken as free inputs. UNSAT at size s implies UNSAT at every smaller size (pad with dead gates)."""
import sys, time, itertools
sys.path.insert(0, '../machine')
from exact import synth
def mux(c, x, y): return x if c else y          # c ? x : y
def comp(x, y, r, s):
    return (r if x == y else y), (x if s else y), (y if s else x)
def g1(v):
    a, b, r, s = v
    return comp(a, b, r, s)
def g12(v):
    a, b, c, r1, s1, r2, s2 = v
    r1o, a1, b1 = comp(a, b, r1, s1)
    r2o, b2, c2 = comp(b1, c, r2, s2)
    return r1o, r2o, a1, b2, c2
def g123(v):
    a, b, c, r1, s1, r2, s2, r3, s3 = v
    r1o, a1, b1 = comp(a, b, r1, s1)
    r2o, b2, c2 = comp(b1, c, r2, s2)
    r3o, a3, b3 = comp(a1, b2, r3, s3)
    return r1o, r2o, r3o, a3, b3, c2
def g2l(v):
    a1, b1, a0, b0, r, s = v
    rm, a0o, b0o = comp(a0, b0, r, s)
    ro, a1o, b1o = comp(a1, b1, rm, s)
    return ro, a1o, b1o, a0o, b0o
GAD = {'g2l': (g2l, 6, 14), 'g1': (g1, 4, 7), 'g12': (g12, 7, 14), 'g123': (g123, 9, 21)}
if __name__ == "__main__":
    name = sys.argv[1]; s = int(sys.argv[2]); tl = float(sys.argv[3])
    f, n, std = GAD[name]
    rows = list(range(1 << n))
    outs = [f([(x >> p) & 1 for p in range(n)]) for x in rows]
    T = [[o[h] for o in outs] for h in range(len(outs[0]))]
    t = time.time(); r = synth(n, rows, T, s, timeout=tl)
    print(name, 'std', std, 'size', s, r[0], f'{time.time()-t:.1f}s', r[1:] if r[0] == 'SAT' else '', flush=True)
