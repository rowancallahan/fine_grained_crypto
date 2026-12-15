"""Min-NAND swap cell: inputs s,a,b (s=1 means a<=b i.e. keep order); outputs min, max (2 outputs)."""
import nandsat as ns
from pysat.solvers import Solver
def run(fs, N, s):
    ns.targets = lambda kind,n,w: [[f(x) for x in range(1<<N)] for f in fs]
    Nn, W, S, G, cl = ns.build('x',N,1,s)
    sol = Solver(name='cadical153', bootstrap_with=cl)
    if not sol.solve(): return None
    m = set(l for l in sol.get_model() if l>0)
    return ns.decode(m,Nn,W,S,G,len(fs))
b=lambda x,i:(x>>i)&1
# inputs: 0=s,1=a,2=b.  ns=s case: s=1 -> min=a,max=b ; s=0 -> min=b,max=a
mn = lambda x: b(x,1) if b(x,0) else b(x,2)
mx = lambda x: b(x,2) if b(x,0) else b(x,1)
for s in range(1,12):
    r = run([mn,mx],3,s)
    if r: print('swap cell size',s,r); break
# same with s given as complement polarity (input = not-le)
mn2 = lambda x: b(x,2) if b(x,0) else b(x,1)
mx2 = lambda x: b(x,1) if b(x,0) else b(x,2)
for s in range(1,12):
    r = run([mn2,mx2],3,s)
    if r: print('swap cell (s=gt) size',s,r); break
