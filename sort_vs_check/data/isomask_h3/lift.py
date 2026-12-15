"""Lift an S2-level family to a full sorter family with large kill at top_i := 0 (the k2-lead's mux lift).
S' = { v_j & top_i } + Gen (copy of the sorter on inputs v_j & top_i) + Spec (copy with top_i := 0) + mux(top_i, Gen_p, Spec_p).
Then S'|top_i:=0 = Spec u trivial, so S2' has the same classes as S|top_i:=0, while kill(top_i:=0) >= 3.
usage: python3 lift.py in.json i out.json"""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'cell33'))
import thinmask as tm
c = tm.load(sys.argv[1]); ti = int(sys.argv[2]) * c['w']; V = c['n'] * c['w']
gates = []
def g(op, a, b): gates.append([list(op), a, b]); return V + len(gates) - 1
def copy(inmap):
    m = dict(inmap); m[-1] = -1
    for k, (op, a, b) in enumerate(c['gates']):
        m[V + k] = g(op, m[a], m[b])
    return m
AND = (0, 0, 0, 1); ANDN = (0, 0, 1, 0); OR = (0, 1, 1, 1)
mj = {j: (ti if j == ti else g(AND, j, ti)) for j in range(V)}
Gm = copy(mj)
Sm = copy({j: (-1 if j == ti else j) for j in range(V)})
outs = []
for p in c['outputs']:
    gp, sp = Gm[p], Sm[p]
    outs.append(g(OR, g(AND, ti, gp), g(ANDN, sp, ti)))
json.dump({'n': c['n'], 'w': c['w'], 'gates': gates, 'outputs': outs}, open(sys.argv[3], 'w'))
print('gates', len(gates))
