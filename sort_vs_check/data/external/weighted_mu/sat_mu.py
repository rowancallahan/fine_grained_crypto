"""Exact small-cell search for the weighted measure: for a target (checker cell or the comparator step cell) and gate count s,
the MAXIMUM number of inverters t_max(s) over all NAND circuits of exactly s gates (SAT, nand/nandsat.py encoding + cardinality).
mu_alpha(s,t)=s-(1-alpha)t is minimised at t_max(s), so  mu*_alpha = min_s [ s-(1-alpha) t_max(s) ]  (s ranges over a window above the
minimum size; larger s are only reported up to the window, so mu*_0 is a window upper bound that is exact if the trend is flat).
usage: sat_mu.py KIND n w smin smax [timeout_s]   KIND in {check, step}"""
import sys,os,json,time,threading
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,os.path.join(HERE,'..','..','nand'))
import nandsat
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
def step_targets(kind,n,w):
    # inputs a=0,b=1,z=2 (position p); z' = maj(~a,b,z)
    return [[int(((1-((x>>0)&1))+((x>>1)&1)+((x>>2)&1))>=2) for x in range(8)]]
def solve_atleast(kind,n,w,s,t,tmo):
    N,W,S,G,cl=nandsat.build(kind,n,w,s)
    invs=[S[i,j,j] for i in range(N,W) for j in range(i)]
    top=max(abs(l) for c in cl for l in c)
    if t>0:
        enc=CardEnc.atleast(lits=invs,bound=t,top_id=top,encoding=EncType.seqcounter); cl=cl+enc.clauses
    sol=Solver(name='cadical153',bootstrap_with=cl)
    res=[None]
    def run(): res[0]=sol.solve()
    th=threading.Thread(target=run,daemon=True); th.start(); th.join(tmo)
    if th.is_alive(): return 'TIMEOUT',None
    if not res[0]: return 'UNSAT',None
    m=set(l for l in sol.get_model() if l>0)
    gates,outs=nandsat.decode(m,N,W,S,G,1)
    return 'SAT',(gates,outs)
if __name__=='__main__':
    kind,n,w,smin,smax=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
    tmo=float(sys.argv[6]) if len(sys.argv)>6 else 300
    if kind=='step':
        nandsat.targets=lambda k,n_,w_: step_targets(k,n_,w_)
        kind='check'; n,w=3,1
    out=[]
    for s in range(smin,smax+1):
        t=0; best=None; status='UNSAT-at-size'
        while True:
            st,sol=solve_atleast(kind,n,w,s,t,tmo)
            if st=='SAT': best=(t,sol); t+=1; continue
            status=st if best else ('size-infeasible' if st=='UNSAT' else st); break
        rec=dict(s=s,tmax=best[0] if best else None,status=status,gates=best[1][0] if best else None,out=best[1][1] if best else None)
        print(json.dumps(dict(kind=sys.argv[1],n=n,w=w,**rec)),flush=True)
