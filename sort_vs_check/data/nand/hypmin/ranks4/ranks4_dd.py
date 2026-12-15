import sys, time, threading
import sys, os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from hypmin import *
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
def solve_dd(n,K,Dr,md,req,tmo=600):
    cl,pool,f=build(n,K,Dr,req,None)
    A=atoms(n); names=list(A); dead=[]
    for i in range(K):
        d=pool.id(('dead',i)); dead.append(d)
        ras=[pool.id(('ra',i,a)) for a in names]
        for r in ras: cl.append([-r,d])
        cl.append([-d]+ras)
    cl+=CardEnc.atmost(lits=dead,bound=md,vpool=pool,encoding=EncType.seqcounter).clauses
    s=Glucose4(bootstrap_with=cl)
    t=threading.Timer(tmo,lambda:s.interrupt()); t.start()
    r=s.solve_limited(expect_interrupt=True); t.cancel()
    if r is None: s.delete(); return 'TIMEOUT',None
    if not r: s.delete(); return 'UNSAT',None
    m=set(l for l in s.get_model() if l>0); P=1<<(n+1)
    tabs=[[1 if f(i,p) in m else 0 for p in range(P)] for i in range(K)]
    s.delete(); return 'SAT',tabs
if __name__=='__main__':
    n,K0,K1,Dr,md,hyp,tmo=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),sys.argv[6],int(sys.argv[7])
    T={r:thr(n,r) for r in range(1,n+2)}
    H={'m2M':[T[n+1],T[n],T[1]],'m23':[T[n+1],T[n],T[n-1]],'m2':[T[n+1],T[n]],'mm':[T[n+1],T[1]],'all':[T[r] for r in range(1,n+2)]}[hyp]
    for K in range(K0,K1+1):
        t0=time.time(); st,tabs=solve_dd(n,K,Dr,md,H,tmo)
        print(hyp,'n=%d K=%d drop<=%d deaths<=%d'%(n,K,Dr,md),st,'%.0fs'%(time.time()-t0),flush=True)
        if st=='SAT': print('  drop',drop_of(n,tabs),[''.join(map(str,t)) for t in tabs],flush=True)
