import sys, itertools, time, threading
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
def run(K,D,n=4,tl=100,inverter=False):
    N=n; R=1<<N; W=N+K
    cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    cl=[]
    val=[[None]*R for _ in range(W)]
    for p in range(N):
        for r in range(R): val[p][r]=True if (r>>p)&1 else False
    # gate vars
    sel={}
    for g in range(K):
        w=N+g
        for j in range(w):
            for k in range(j,w):
                sel[(g,j,k)]=nv()
        for r in range(R): val[w][r]=nv()
        cl.append([sel[(g,j,k)] for j in range(w) for k in range(j,w)])
        ks=[sel[(g,j,k)] for j in range(w) for k in range(j,w)]
        for a in range(len(ks)):
            for b in range(a+1,len(ks)): cl.append([-ks[a],-ks[b]])
        for j in range(w):
            for k in range(j,w):
                s=sel[(g,j,k)]
                for r in range(R):
                    # v = NAND(val j, val k)
                    def lit(x,neg=False): return x
                    a=val[j][r]; b=val[k][r]; o=val[w][r]
                    # build clauses handling constants
                    def L(x,sign): # literal list for x==sign ; return None if satisfied-true, [] if false
                        if x is True: return None if sign else []
                        if x is False: return None if not sign else []
                        return [x if sign else -x]
                    # s & a & b -> -o ; s & -a -> o ; s & -b -> o
                    for (conds,out) in (([(a,True),(b,True)],False),([(a,False)],True),([(b,False)],True)):
                        c=[-s]; ok=True
                        for x,sg in conds:
                            lt=L(x,not sg)  # clause literal: negation of condition
                            if lt is None: ok=False;break
                            c+=lt
                        if not ok: continue
                        lt=L(o,out)
                        if lt is None: continue
                        c+=lt; cl.append(c)
    # nonconstant/non-literal full
    def diffvar(x,y,rows):
        # returns var d meaning exists row in rows with x!=y (only needs d -> exists)
        ds=[]
        for r in rows:
            a,b=x[r],y[r]
            e=nv(); ds.append(e)
            # e -> a!=b
            if isinstance(a,bool) and isinstance(b,bool):
                if a==b: cl.append([-e])
            elif isinstance(a,bool): cl.append([-e, -b if a else b])
            elif isinstance(b,bool): cl.append([-e, -a if b else a])
            else: cl.append([-e,a,b]); cl.append([-e,-a,-b])
        d=nv(); cl.append([-d]+ds); return d
    allrows=list(range(R)); t0rows=[r for r in range(R) if not r&1]
    const0=[False]*R; const1=[True]*R
    for g in range(K):
        w=N+g
        for ref in [const0,const1]+[val[p] for p in range(N)]:
            cl.append([diffvar(val[w],ref,allrows)])
    for g in range(K):
        for h in range(g+1,K):
            cl.append([diffvar(val[N+g],val[N+h],allrows)])
    # used
    # outputs: each target must equal some wire
    tgt=[[1 if bin(r).count('1')>=N-q else 0 for r in range(R)] for q in range(N)]
    used=[[] for _ in range(K)]
    for (g,j,k),s in sel.items():
        for x in (j,k):
            if x>=N: used[x-N].append(s)
    osel=[]
    for q in range(N):
        os_=[]
        for g in range(K):
            o=nv(); os_.append(o); used[g].append(o)
            for r in range(R):
                x=val[N+g][r]
                cl.append([-o, x if tgt[q][r] else -x])
        cl.append(os_)
    for g in range(K): cl.append(used[g])
    # image: z vars
    z=[nv() for _ in range(K)]
    for g in range(K):
        w=N+g
        # z -> restricted nonconst and not literal a,b,e (inputs 1..)
        for ref in [const0,const1]+[val[p] for p in range(1,N)]:
            d=diffvar(val[w],ref,t0rows); cl.append([-z[g],d])
    for g in range(K):
        for h in range(g+1,K):
            d=diffvar(val[N+g],val[N+h],t0rows); cl.append([-z[g],-z[h],d])
    # at most D gates not in Z
    enc=CardEnc.atmost(lits=[-x for x in z],bound=D,top_id=cnt[0],encoding=EncType.seqcounter)
    cl+=enc.clauses
    S=Solver(name='cadical153',bootstrap_with=cl)
    res=[None]
    def work(): res[0]=S.solve()
    th=threading.Thread(target=work,daemon=True); th.start(); th.join(tl)
    if th.is_alive(): return 'timeout'
    if res[0]:
        m=set(l for l in S.get_model() if l>0)
        gates=[]
        for g in range(K):
            for (gg,j,k),s in sel.items():
                if gg==g and s in m: gates.append((j,k))
        return ('SAT',gates)
    return 'UNSAT'
if __name__=='__main__':
    K,D=int(sys.argv[1]),int(sys.argv[2]); t=time.time()
    print(K,D,run(K,D,tl=int(sys.argv[3]) if len(sys.argv)>3 else 100),time.time()-t)
