"""Exact B2 synthesis by SAT (Kojevnikov-Kulikov-Yaroslavtsev style) for LE_w and carry-in variant.
usage: python3 synth.py w s [cin]"""
import sys, itertools, time, os
DC=bool(os.environ.get('DC'))
from pysat.solvers import Cadical153
def target(w, cin):
    n = 2*w + (1 if cin else 0) + (1 if os.environ.get('YOR') else 0)
    rows=[]
    for x in range(1<<n):
        bits=[(x>>i)&1 for i in range(n)]
        # inputs: a_0..a_{w-1} MSB first, b_0..b_{w-1}, then c
        a=0;b=0
        for i in range(w): a=2*a+bits[i]; b=2*b+bits[w+i]
        c = bits[2*w] if cin else 1
        # carry-in c: [a<b or (a==b and c)]
        v = int(a<b or (a==b and c==1))
        if os.environ.get('YOR'):
            yv=bits[2*w] if not cin else bits[2*w+1]
            v = v|yv
        if DC and a==b: v=None
        rows.append((bits,v))
    return n,rows
def solve(w,s,cin=False):
    n,rows=target(w,cin)
    R=len(rows)
    nv=[0]
    def new():
        nv[0]+=1; return nv[0]
    # x[i][t]: value of node i (0..n+s-1) on row t. inputs fixed.
    X={}
    for i in range(n+s):
        for t in range(R): 
            if i>=n: X[i,t]=new()
    cl=[]
    TRUE=new(); cl.append([TRUE])
    def val(i,t):
        if i<n:
            return TRUE if rows[t][0][i] else -TRUE
        return X[i,t]
    # selection vars
    sel={}
    for g in range(s):
        i=n+g
        for j in range(i):
            for k in range(j+1,i):
                sel[g,j,k]=new()
        cl.append([sel[g,j,k] for j in range(i) for k in range(j+1,i)])
        # at most one not needed strictly but helps
        vs=[sel[g,j,k] for j in range(i) for k in range(j+1,i)]
        for p in range(len(vs)):
            for q in range(p+1,len(vs)): cl.append([-vs[p],-vs[q]])
    # op bits: f01,f10,f11 (f00=0 normal)
    op={}
    for g in range(s):
        for key in ((0,1),(1,0),(1,1)): op[g,key]=new()
        # nontrivial: not constant0/ projection etc: exclude ops that are 0, a, b (f01,f10,f11): forbid (0,0,0),(0,1,1)=a? 
        f01,f10,f11=op[g,(0,1)],op[g,(1,0)],op[g,(1,1)]
        # normal f00=0: functions: f=(f01,f10,f11): a: f10=1,f11=1,f01=0 ; b: f01=1,f11=1,f10=0 ; zero
        cl.append([f01,f10,f11])
        cl.append([f01,-f10,-f11,])  # forbid a=(0,1,1)
        cl.append([-f01,f10,-f11])   # forbid b=(1,0,1)
    for g in range(s):
        i=n+g
        for j in range(i):
            for k in range(j+1,i):
                sv=sel[g,j,k]
                for t in range(R):
                    for a in (0,1):
                        for b in (0,1):
                            for c in (0,1):
                                # if sel & val(j)=a & val(k)=b then X = f(a,b), c=value of X
                                head=[-sv, -val(j,t) if a else val(j,t), -val(k,t) if b else val(k,t)]
                                if a==0 and b==0:
                                    if c==0: cl.append(head+[-X[i,t]])
                                    # f00=0: X false
                                    continue
                                fv=op[g,(a,b)]
                                if c==1: cl.append(head+[-fv, X[i,t]])
                                else: cl.append(head+[fv, -X[i,t]])
    # output = last gate (wlog), up to negation: out value = X or not X; normal gates: last gate may be negated
    # allow output negation
    neg=new()
    for t in range(R):
        v=rows[t][1]
        if v is None: continue
        o=X[n+s-1,t]
        # o xor neg == v
        if v: cl += [[o,neg],[-o,-neg]]
        else: cl += [[o,-neg],[-o,neg]]
    # every gate used (last used by output; others must be used)
    for g in range(s-1):
        i=n+g
        users=[sel[h,j,k] for h in range(g+1,s) for j in range(n+h) for k in range(j+1,n+h) if j==i or k==i]
        cl.append(users)
    # ordering symmetry: gate g's second input index nondecreasing? skip
    sol=Cadical153(bootstrap_with=cl)
    t0=time.time()
    r=sol.solve()
    if r and os.environ.get('SHOW'):
        m=set(x for x in sol.get_model() if x>0)
        for g in range(s):
            i=n+g
            for (gg,j,k),v in sel.items():
                if gg==g and v in m:
                    f=[int(op[g,key] in m) for key in ((0,1),(1,0),(1,1))]
                    print('gate',i,'= f',f,'of',j,k)
        print('neg',neg in m)
        # tie-break table for diagonal rows
        for t in range(R):
            if rows[t][1] is None:
                print(rows[t][0], int(X[n+s-1,t] in m)^int(neg in m))
    return r, time.time()-t0
if __name__=="__main__":
    w=int(sys.argv[1]); s=int(sys.argv[2]); cin=len(sys.argv)>3
    print(w,s,cin,solve(w,s,cin),flush=True)
