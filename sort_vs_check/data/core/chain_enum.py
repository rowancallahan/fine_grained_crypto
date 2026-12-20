"""All 3-input gadgets g(a,b,t) -> t' depending on all three inputs, up to negating inputs/output
and swapping a,b. For each: C(g), C(chain_2), C(chain_3) (free initial state, output = final state).
usage: chain_enum.py T PAR"""
import sys, itertools
from multiprocessing import Pool
from chain_core import mincost
T=float(sys.argv[1]); PAR=int(sys.argv[2])
def tt(f): return tuple(f(a,b,t) for a in (0,1) for b in (0,1) for t in (0,1))
def fn(code): return lambda a,b,t: (code>>(4*a+2*b+t))&1
def canon(code):
    best=None
    for na,nb,nt,no,sw in itertools.product((0,1),repeat=5):
        def h(a,b,t):
            if sw: a,b=b,a
            return fn(code)(a^na,b^nb,t^nt)^no
        c=sum(h(a,b,t)<<(4*a+2*b+t) for a in (0,1) for b in (0,1) for t in (0,1))
        best=c if best is None or c<best else best
    return best
def essential(code):
    f=fn(code)
    for i in range(3):
        if all(f(*v)==f(*[v[j]^(j==i) for j in range(3)]) for v in itertools.product((0,1),repeat=3)): return False
    return True
reps=sorted({canon(c) for c in range(256) if essential(c)})
def job(code):
    f=fn(code); out=[code]
    for L in (1,2,3):
        NI=2*L+1
        def F(inp,L=L):
            s=inp[2*L]
            for l in range(L): s=f(inp[2*l],inp[2*l+1],s)
            return [s]
        out.append(mincost(NI,F,T=T))
    return out
if __name__=='__main__':
    print('representatives:',len(reps),flush=True)
    for code,c1,c2,c3 in map(job,reps):
        add = 'ADDITIVE' if (c2==2*c1 and c3==3*c1) else ('LESS' if (isinstance(c2,int) and c2<2*c1) or (isinstance(c3,int) and c3<3*c1) else '?')
        print(f'g={code:08b} C(g)={c1} chain2={c2} chain3={c3} {add}',flush=True)
