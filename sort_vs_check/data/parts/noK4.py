# SAT: two-key w-bit sorter with G gates, no gate equal (up to complement) to x^y, x&~y, ~x&y (x=a0,y=b0).
import sys
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc
w, G = int(sys.argv[1]), int(sys.argv[2]); n = 2; N = n*w; R = 1 << N
def keys(r): return [sum(((r >> (i*w+j)) & 1) << (w-1-j) for j in range(w)) for i in range(n)]
def outs(r):
    s = sorted(keys(r)); return [(s[i] >> (w-1-j)) & 1 for i in range(n) for j in range(w)]
X, Y = 0, w
forb = []
for f in (lambda x,y: x^y, lambda x,y: x&(1-y), lambda x,y: (1-x)&y):
    v = [f((r>>X)&1, (r>>Y)&1) for r in range(R)]; forb += [v, [1-b for b in v]]
pool = IDPool(); V = lambda *a: pool.id(a); cl = []
val = lambda r, k: V('v', r, k)
for r in range(R):
    for i in range(N): cl.append([val(r,i)] if (r>>i)&1 else [-val(r,i)])
for g in range(G):
    k = N + g; pairs = [(a,b) for a in range(k) for b in range(a+1,k)]
    sel = [V('s',k,a,b) for a,b in pairs]; cl.append(sel); cl.extend(CardEnc.atmost(sel,1,vpool=pool).clauses)
    for (a,b),s in zip(pairs,sel):
        for r in range(R):
            for va in (0,1):
                for vb in (0,1):
                    o = V('op',k,va,vb); lits=[-s, val(r,a) if va==0 else -val(r,a), val(r,b) if vb==0 else -val(r,b)]
                    cl += [lits+[-o,val(r,k)], lits+[o,-val(r,k)]]
    for fv in forb: cl.append([(-val(r,k) if fv[r] else val(r,k)) for r in range(R)])
for o in range(N):
    tg = [outs(r)[o] for r in range(R)]
    sel = [V('o',o,k) for k in range(N+G)]; cl.append(sel)
    for k in range(N+G):
        for r in range(R): cl.append([-V('o',o,k), val(r,k) if tg[r] else -val(r,k)])
s = Cadical153(bootstrap_with=cl); res = s.solve()
print('w',w,'G',G,'SAT' if res else 'UNSAT', flush=True)
if res:
    m = set(x for x in s.get_model() if x>0)
    for g in range(G):
        k=N+g
        for a in range(k):
            for b in range(a+1,k):
                if V('s',k,a,b) in m: print(' g%d=%s(%d,%d)'%(k,''.join(str(int(V('op',k,x,y) in m)) for x in (0,1) for y in (0,1)),a,b))
    print(' outs', [next(k for k in range(N+G) if V('o',o,k) in m) for o in range(N)])
