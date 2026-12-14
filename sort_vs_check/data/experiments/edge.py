import sys, itertools
from synth import synth
m=int(sys.argv[1]); kind=sys.argv[2]; k=int(sys.argv[3]); tl=int(sys.argv[4])
def val(bits): 
    v=0
    for x in bits: v=2*v+x
    return v
def split(v): return [(v>>(m-1-i))&1 for i in range(m)]
rows=[]
if kind=='top':   # inputs c, a(m bits), b(m bits) -> s, min bits, max bits
    for x in itertools.product((0,1),repeat=1+2*m):
        c=x[0];A=val(x[1:1+m]);B=val(x[1+m:])
        s=c if A==B else int(A>B)
        rows.append((x,(s,)+tuple(split(min(A,B)))+tuple(split(max(A,B)))))
    nd=(0,None)
else:  # low: inputs a,b,s -> c', min, max   (min/max chosen by s)
    for x in itertools.product((0,1),repeat=2*m+1):
        A=val(x[:m]);B=val(x[m:2*m]);s=x[-1]
        mn,mx=(B,A) if s else (A,B)
        rows.append((x,(int(A>B),)+tuple(split(mn))+tuple(split(mx))))
    nd=(0,2*m)
r=synth(len(rows[0][0]),rows,k,tlim=tl,notdep=nd if kind=='low' else None)
print(m,kind,k,r,flush=True)
