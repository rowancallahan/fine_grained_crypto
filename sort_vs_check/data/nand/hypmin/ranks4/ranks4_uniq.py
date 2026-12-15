import sys, time, threading
import sys, os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from hypmin import *
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
# deaths<=md, and for chosen residual tables (list of tables over y-index q), at most 1 member has that image
def solve_d2(n, K, md, req, uniq, tmo=110):
    cl, pool, f = build(n, K, K, req, None)
    A = atoms(n); names = list(A)
    ev = [p for p in range(1<<(n+1)) if p&1==0]
    dead=[]
    for i in range(K):
        d = pool.id(('dead', i)); dead.append(d)
        ras = [pool.id(('ra', i, a)) for a in names]
        for r in ras: cl.append([-r, d])
        cl.append([-d] + ras)
    cl += CardEnc.atmost(lits=dead, bound=md, vpool=pool, encoding=EncType.seqcounter).clauses
    for ui,tab in enumerate(uniq):
        sels=[]
        for i in range(K):
            s=pool.id(('usel',ui,i)); sels.append(s)
            # s <- image equals tab
            cl.append([s]+[(f(i,p) if not tab[q] else -f(i,p)) for q,p in enumerate(ev)])
        cl += CardEnc.atmost(lits=sels, bound=1, vpool=pool, encoding=EncType.seqcounter).clauses
    s = Glucose4(bootstrap_with=cl)
    t = threading.Timer(tmo, lambda: s.interrupt()); t.start()
    r = s.solve_limited(expect_interrupt=True); t.cancel()
    if r is None: s.delete(); return 'TIMEOUT', None
    if not r: s.delete(); return 'UNSAT', None
    m = set(l for l in s.get_model() if l > 0); P = 1 << (n+1)
    tabs = [[1 if f(i, p) in m else 0 for p in range(P)] for i in range(K)]
    s.delete(); return 'SAT', tabs
if __name__=='__main__':
    n,K0,K1,md,which=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5]
    T = {r: thr(n, r) for r in range(1, n+2)}
    req=[T[n+1],T[n],T[1]]
    ev=[p for p in range(1<<(n+1)) if p&1==0]
    res={r:[T[r][p] for p in ev] for r in T}   # residual tables: T_r at x=0
    U={'T':[res[1]],'s':[res[n]],'Ts':[res[1],res[n]]}[which]
    for K in range(K0,K1+1):
        t0=time.time(); st,tabs=solve_d2(n,K,md,req,U)
        print(which,'n=%d K=%d deaths<=%d'%(n,K,md),st,'%.0fs'%(time.time()-t0),flush=True)
        if st=='SAT': print('  drop',drop_of(n,tabs),[''.join(map(str,t)) for t in tabs],flush=True)
