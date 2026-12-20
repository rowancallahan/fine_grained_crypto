"""Bottom-level cost with free prefix functions.
n keys, one bit each (bottom bits); prefix order = any weak order on n keys.
A gate input may be: a bottom bit, an earlier gate, or FREE (an arbitrary function of the
prefix order, chosen by the solver; costs nothing). Counted gates: s.
Outputs: the bottom bits of the sorted keys (key value = (prefix level, bit)), each equal
to some gate or bottom bit, up to complement.
usage: python3 bottom_free.py n s [timeout_s]
"""
import sys, itertools, threading
from pysat.solvers import Solver
from pysat.card import CardEnc

n, s = int(sys.argv[1]), int(sys.argv[2])
TO = float(sys.argv[3]) if len(sys.argv) > 3 else 120

# weak orders: level vectors up to relabel (levels 0..n-1, used levels contiguous from 0)
orders = sorted({tuple(sorted(set(l)).index(v) for v in l) for l in itertools.product(range(n), repeat=n)})
pts = [(o, b) for o in orders for b in itertools.product((0, 1), repeat=n)]
P = len(pts)
def target(o, b):
    keys = sorted(range(n), key=lambda i: (o[i], b[i]))
    return [b[keys[r]] for r in range(n)]
T = [[target(o, b)[r] for (o, b) in pts] for r in range(n)]
assert all(len(set(T[r])) == 2 for r in range(n))

cnt = [0]
def var():
    cnt[0] += 1
    return cnt[0]
cl = []
FREE = 'F'
# value vars: inputs are constants per point
def inval(i, p): return pts[p][1][i]
g = [[var() for _ in range(P)] for _ in range(s)]   # gate values
op = [[var() for _ in range(4)] for _ in range(s)]  # op truth table index 2a+b
sel = []      # sel[k][slot] = dict option -> var
fr = []
ctl = []
oidx = {o: i for i, o in enumerate(orders)}
for k in range(s):
    opts = [('x', i) for i in range(n)] + [('g', j) for j in range(k)] + [(FREE, None), ('C', None)]
    sk = []
    for slot in range(2):
        d = {o: var() for o in opts}
        enc = CardEnc.equals(lits=list(d.values()), bound=1, top_id=cnt[0])
        cl.extend(enc.clauses)
        cnt[0] = max(cnt[0], enc.nv)
        sk.append(d)
    cl.append([-sk[0][(FREE, None)], -sk[1][(FREE, None)]]); cl.append([-sk[0][('C', None)], -sk[1][('C', None)]]); cl.append([-sk[0][(FREE, None)], -sk[1][('C', None)]]); cl.append([-sk[0][('C', None)], -sk[1][(FREE, None)]])
    # normal form: slot0 option index < slot1 option index (op absorbs the transpose)
    for i0, o0 in enumerate(opts):
        for i1, o1 in enumerate(opts):
            if i1 <= i0:
                cl.append([-sk[0][o0], -sk[1][o1]])
    # normal form: op(0,0)=0 (negation absorbed by readers); op depends on both inputs
    t = op[k]
    cl.append([-t[0]])
    cl.append([t[0], t[1], t[2], t[3]]); cl.append([-t[0], -t[1], -t[2], -t[3]])
    for a0, a1, b0, b1 in ((0, 2, 1, 3), (0, 1, 2, 3)):
        # depends on input: rows differ somewhere
        x1, x2 = var(), var()
        cl.append([x1, x2])
        cl.append([-x1, t[a0], t[a1]]); cl.append([-x1, -t[a0], -t[a1]])
        cl.append([-x2, t[b0], t[b1]]); cl.append([-x2, -t[b0], -t[b1]])
    sel.append(sk)
    fr.append([[var() for _ in orders] for _ in range(2)])
    cv = [[var() for _ in range(P)] for _ in range(2)]
    ctl.append(cv)
    zero_pts = [p for p in range(P) if all(v == 0 for v in pts[p][1])]
    for sl in range(2):
        # nonconstant over the orders on the zero-bit points
        cl.append([cv[sl][p] for p in zero_pts]); cl.append([-cv[sl][p] for p in zero_pts])
    # input value vars per slot per point
    iv = [[var() for _ in range(P)] for _ in range(2)]
    for slot in range(2):
        for o, v in sk[slot].items():
            for p in range(P):
                a = iv[slot][p]
                if o[0] == 'x':
                    c = inval(o[1], p)
                    cl.append([-v, a if c else -a])
                elif o[0] == 'g':
                    b = g[o[1]][p]
                    cl.append([-v, -a, b]); cl.append([-v, a, -b])
                elif o[0] == FREE:
                    b = fr[k][slot][oidx[pts[p][0]]]
                    cl.append([-v, -a, b]); cl.append([-v, a, -b])
                else:
                    b = ctl[k][slot][p]
                    cl.append([-v, -a, b]); cl.append([-v, a, -b])
    for p in range(P):
        a, b, y = iv[0][p], iv[1][p], g[k][p]
        for va in (0, 1):
            for vb in (0, 1):
                t = op[k][2 * va + vb]
                la = -a if va else a
                lb = -b if vb else b
                cl.append([la, lb, -t, y]); cl.append([la, lb, t, -y])
outsel = []
# outputs: each target equals some gate up to complement (inputs never equal targets for n>=2)
for r in range(n):
    ch = []
    for k in range(s):
        for neg in (0, 1):
            v = var(); ch.append(v)
            for p in range(P):
                want = T[r][p] ^ neg
                cl.append([-v, g[k][p] if want else -g[k][p]])
    cl.append(ch)
    outsel.append(ch)
# every gate is used by a later gate or an output
for k in range(s):
    users = [sel[j][sl][('g', k)] for j in range(k + 1, s) for sl in range(2)]
    users += [outsel[r][2 * k + neg] for r in range(n) for neg in (0, 1)]
    cl.append(users)
# symmetry: every gate used (by a later gate or an output) is not enforced; fine.
import os
S = Solver(name=os.environ.get('SV','glucose4'), bootstrap_with=cl)
timer = threading.Timer(TO, S.interrupt); timer.start()
res = S.solve_limited(expect_interrupt=True)
timer.cancel()
print(f"solver={os.environ.get('SV','glucose4')} n={n} s={s} points={P} orders={len(orders)} result={'SAT' if res else ('UNSAT' if res is False else 'UNKNOWN(timeout)')}")
if res:
    m = set(l for l in S.get_model() if l > 0)
    for k in range(s):
        ins = [next(o for o, v in sel[k][sl].items() if v in m) for sl in range(2)]
        print(k, ins, [int(op[k][t] in m) for t in range(4)])
