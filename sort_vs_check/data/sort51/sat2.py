"""SAT: min gates for a partial-input circuit. usage: sat2.py na nb s  -> merge of sorted a(na) and b(nb) thresholds into na+nb sorted outputs (SAT)."""
import sys,itertools,time,json
from pysat.solvers import Solver
def synth(cols, targets, s, solver='cadical195'):
    """cols: list of input columns (lists of 0/1 over rows); targets: list of columns. returns gate list or None"""
    N=len(cols); R=len(cols[0]); W=N+s
    cnt=itertools.count(1)
    X={(i,r):next(cnt) for i in range(N,W) for r in range(R)}
    S={(i,j,k):next(cnt) for i in range(N,W) for k in range(i) for j in range(k)}
    F={(i,p,q):next(cnt) for i in range(N,W) for p in (0,1) for q in (0,1)}
    G={(h,i):next(cnt) for h in range(len(targets)) for i in range(W)}
    cl=[]
    def lit(i,r,val):  # literal asserting wire i row r == val ; returns True/False/int
        if i<N: return cols[i][r]==val
        return X[i,r] if val else -X[i,r]
    for h,t in enumerate(targets):
        cl.append([G[h,i] for i in range(W)])
        for i in range(W):
            for r in range(R):
                l=lit(i,r,t[r])
                if l is True: continue
                cl.append([-G[h,i]]+([] if l is False else [l]))
    for i in range(N,W):
        sel=[S[i,j,k] for k in range(i) for j in range(k)]
        cl.append(sel)
        for a,b in itertools.combinations(sel,2): cl.append([-a,-b])
        for k in range(i):
            for j in range(k):
                for r in range(R):
                    for b in (0,1):
                        for c in (0,1):
                            lj=lit(j,r,b); lk=lit(k,r,c)
                            if lj is False or lk is False: continue
                            for a in (0,1):
                                c0=[-S[i,j,k],-F[i,b,c] if a else F[i,b,c]]  # F=a
                                # if S and F[b,c]==a then X==a
                                c0=[-S[i,j,k]]
                                if lj is not True: c0.append(-lj)
                                if lk is not True: c0.append(-lk)
                                c0.append(-F[i,b,c] if a else F[i,b,c])
                                xl=X[i,r]
                                c0.append(xl if a else -xl)
                                cl.append(c0)
        # non-degenerate: require gate not constant/copy -> (skip) ; every gate used
        use=[S[i2,j,k] for i2 in range(i+1,W) for k in range(i2) for j in range(k) if i in (j,k)]+[G[h,i] for h in range(len(targets))]
        cl.append(use)
    # all inputs that matter could be unused: no constraint
    sol=Solver(name=solver,bootstrap_with=cl)
    t0=time.time(); ok=sol.solve(); dt=time.time()-t0
    if not ok: return None,dt
    m=set(l for l in sol.get_model() if l>0); gates=[]
    for i in range(N,W):
        (j,k),=[(j,k) for k in range(i) for j in range(k) if S[i,j,k] in m]
        gates.append([j,k,[int(F[i,p,q] in m) for p in (0,1) for q in (0,1)]])
    outs=[[i for i in range(W) if G[h,i] in m][0] for h in range(len(targets))]
    return {'gates':gates,'outputs':outs},dt
def merge_rows(na,nb):
    rows=[]
    for p in range(na+1):
        for q in range(nb+1): rows.append((p,q))  # weights of A and B
    cols=[[int(p>=i) for p,q in rows] for i in range(1,na+1)]+[[int(q>=i) for p,q in rows] for i in range(1,nb+1)]
    tg=[[int(p+q>=k) for p,q in rows] for k in range(1,na+nb+1)]
    return cols,tg
if __name__=='__main__':
    na,nb,s=map(int,sys.argv[1:4])
    cols,tg=merge_rows(na,nb)
    c,dt=synth(cols,tg,s)
    print(json.dumps({'na':na,'nb':nb,'s':s,'res':'SAT' if c else 'UNSAT','time':round(dt,2),'circ':c}))
