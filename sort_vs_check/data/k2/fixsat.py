# Checker SAT with some fixed precomputed gates given as extra inputs. usage: fixsat.py n G preset
import sys
from pysat.solvers import Cadical153
from pysat.formula import IDPool
n, G, preset = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
w = 2; N = n*w; R = 1 << N
def bits(x): return [(x>>p)&1 for p in range(N)]
def keys(x):
    b = bits(x); return [(b[2*i], b[2*i+1]) for i in range(n)]
def fixed(x):
    k = keys(x); h=[a for a,_ in k]; l=[b for _,b in k]
    t = [l[i] & (1-l[i+1]) for i in range(n-1)]
    out = []
    if 't' in preset: out += t
    if 'x' in preset:   # h_i ^ t_{i-1}, h_i ^ t_i for internal i
        for i in range(1,n-1): out += [h[i]^t[i-1], h[i]^t[i]]
    if 'y' in preset:   # h_i ^ t_i for all gaps
        out += [h[i]^t[i] for i in range(n-1)]
    if 'z' in preset:   # h_{i+1} ^ t_i
        out += [h[i+1]^t[i] for i in range(n-1)]
    return out
NF = len(fixed(0)); nin = N + NF
def target(x):
    v = [2*a+b for a,b in keys(x)]; return int(v == sorted(v))
pool = IDPool(); V = lambda *a: pool.id(a); cl = []
def val(r,k): return V('v',r,k)
for r in range(R):
    ins = bits(r) + fixed(r)
    for k,t in enumerate(ins): cl.append([val(r,k)] if t else [-val(r,k)])
for g in range(G):
    k = nin+g
    pairs = [(a,b) for a in range(k) for b in range(a+1,k)]
    sel = [V('s',k,a,b) for a,b in pairs]
    cl.append(sel)
    from pysat.card import CardEnc
    cl.extend(CardEnc.atmost(sel, 1, vpool=pool).clauses)
    for (a,b),s in zip(pairs,sel):
        for r in range(R):
            for va in range(2):
                for vb in range(2):
                    if (va,vb)==(0,0): continue
                    o = V('op',k,va,vb)
                    lits = [-s, val(r,a) if va==0 else -val(r,a), val(r,b) if vb==0 else -val(r,b)]
                    cl.extend([lits+[-o,val(r,k)], lits+[o,-val(r,k)]])
            # normal form: op(0,0)=0
            cl.append([-s, val(r,a), val(r,b), -val(r,k)])
    o = [V('op',k,a,b) for a,b in ((0,1),(1,0),(1,1))]
    cl.append(o)  # not constant 0
    cl.append([-o[0],o[1],-o[2]]); cl.append([o[0],-o[1],-o[2]])
    if g < G-1: pass
# output = last gate (possibly complemented)
neg = target(0)
for r in range(R):
    t = target(r) ^ neg
    cl.append([val(r,nin+G-1)] if t else [-val(r,nin+G-1)])
s = Cadical153(bootstrap_with=cl)
res = s.solve()
print(n, G, preset, NF, 'SAT' if res else 'UNSAT', flush=True)
if res:
    m = set(x for x in s.get_model() if x>0)
    names = ['%s%d%s'%('',i//2,'h' if i%2==0 else 'l') for i in range(N)] + ['f%d'%j for j in range(NF)]
    nm = lambda z: names[z] if z<nin else 'g%d'%(z-nin)
    for g in range(G):
        k=nin+g
        for a in range(k):
            for b in range(a+1,k):
                if V('s',k,a,b) in m:
                    tt='0'+''.join(str(int(V('op',k,x,y) in m)) for x,y in ((0,1),(1,0),(1,1)))
                    print(' g%d = [%s](%s,%s)'%(g,tt,nm(a),nm(b)))
    print(' out = %sg%d'%('NOT ' if neg else '', G-1))
