import sys,json,glob; sys.path.insert(0,'.')
import pk2_lib as L, pk2_build as PB
# need outputs indices of the w=1 program: match to sorter tables
def prog_outs(n,fn):
    d=json.load(open(fn)); prog=[(tuple(o),a,b) for o,a,b in d['prog']]
    C=L.Ctx(n,1)
    AFF=[0]*(1<<n)
    for m in range(1<<n):
        t=0
        for v in range(n):
            if (m>>v)&1: t^=C.vt[v]
        AFF[m]=t
    T=[]
    for op,a,b in prog:
        A=AFF[-a-1] if a<0 else T[a]; B=AFF[-b-1] if b<0 else T[b]; T.append(C.gate(op,A,B))
    outs=[]
    for f in C.F:
        k=[i for i,t in enumerate(T) if C.canon(t)==C.canon(f)]
        outs.append(k[0] if k else None)
    return prog,outs
if __name__=="__main__":
    n=int(sys.argv[1]); w=int(sys.argv[2]); fn=sys.argv[3]
    prog,outs=prog_outs(n,fn); print('w1 outs',outs)
    g,o=PB.counting_from(n,w,prog,outs); C=L.Ctx(n,w); T=C.tables(g)
    print('exact',all(C.canon(T[x])==C.canon(C.F[i]) for i,x in enumerate(o)),'gates',len(g)); r=C.eval(g); print(r)
    json.dump(dict(n=n,w=w,gates=[[list(op),a,b] for op,a,b in g]),open(sys.argv[4],'w'))
