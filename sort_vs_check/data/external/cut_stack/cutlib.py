"""Gate-level cut / death analysis for NAND sorters (truth tables as python ints; wire x<N input p=i*w+j, key i, bit j=0 MSB; wire N+g gate g)."""
import numpy as np
from math import comb, log2
from pool import C

class A:
    def __init__(s,c):
        s.c=c; s.n,s.w,s.N=c.n,c.w,c.N; N=s.N
        s.M=c.M; s.V=c.V; s.nV=[c.M&~v for v in c.V]; s.tt=c.tt
        s.atoms=c.atoms()
        s.G=range(N,N+len(c.gates))
        # semantic support (variables) per wire
        s.sup=[]
        for x in range(N+len(c.gates)):
            f=s.tt[x]; S=set()
            for p in range(N):
                sh=1<<p
                if ((f>>sh)&s.nV[p])!=(f&s.nV[p]): S.add(p)
            s.sup.append(S)
        s.keys=[{p//s.w for p in S} for S in s.sup]
        s.cons={}                        # consumers: wire -> list of gate wires ; outputs sink as -1
        for g,(a,b) in enumerate(c.gates):
            for u in {a,b}: s.cons.setdefault(u,[]).append(N+g)
        for o in c.outputs: s.cons.setdefault(o,[]).append(-1)
    def rs(s,f,p,cv):
        sh=1<<p
        if cv==0: g=f&s.nV[p]; return g|(g<<sh)
        g=f&s.V[p]; return g|(g>>sh)
    def restr(s,f,R):
        for p,cv in R: f=s.rs(f,p,cv)
        return f
    def isdead(s,g): return g==0 or g==s.M or g in s.atoms
    def dead_sets(s,R):
        """(strict, mergeall) gate sets under restriction R=[(p,c)]: strict = const/atom; mergeall also all members of merge groups (>=2 equal nonconst non-atom)"""
        d=set(); grp={}
        for x in s.G:
            g=s.restr(s.tt[x],R)
            if s.isdead(g): d.add(x)
            else: grp.setdefault(g,[]).append(x)
        m=set(d)
        for g,xs in grp.items():
            if len(xs)>1: m.update(xs)
        return d,m
    # ---- per key
    def deaths(s,k):
        w=s.w; single=set(); singleM=set(); pre=set(); preM=set()
        for j in range(w):
            for cv in (0,1):
                d,m=s.dead_sets([(k*w+j,cv)]); single|=d; singleM|=m
                d,m=s.dead_sets([(k*w+t,cv) for t in range(j+1)]); pre|=d; preM|=m
        return single,pre,single|pre,singleM|preM
    def witness(s,k):
        """side c=0, prefix fixing: returns (witness_min, witnessD, readers). witness_min = out gate, first dying fan-in gate, lowest-index direct reader (per bit)."""
        w,N=s.w,s.N; wm=set(); wd=set(); rd=set()
        for j in range(w):
            R=[(k*w+t,0) for t in range(j+1)]; d,_=s.dead_sets(R); xk=k*w+j
            o=s.c.outputs[j]; D=set()
            if o>=N:
                wm.add(o); D.add(o)
                u,v=s.c.gates[o-N]; fan=[y for y in (u,v) if y>=N and y in d]
                D.update(fan)
                if fan: wm.add(fan[0])
            readers=sorted(N+g for g,(a,b) in enumerate(s.c.gates) if xk in (a,b))
            rd.update(readers); D.update(readers)
            r=[x for x in readers if x not in wm]
            if r: wm.add(r[0])
            wd|=D
        return wm,wd,rd
    def cut(s,k):
        """task def: gate with an input whose keys=={k} and other input with keys not subset of {k}; plus cutB/strict variants"""
        N=s.N; out=set(); outB=set()
        for g,(a,b) in enumerate(s.c.gates):
            x=N+g
            for u,v in ((a,b),(b,a)):
                if u!=v and s.keys[u]=={k} and not s.keys[v]<= {k}: out.add(x)
                if u!=v and s.keys[u] and k not in s.keys[u] and k in s.keys[v]: outB.add(x)
        return out,outB
    def Rk(s,k):
        n,w,N=s.n,s.w,s.N; rows=1<<N
        arr=[]
        for o in s.c.outputs:
            b=np.unpackbits(np.frombuffer(s.tt[o].to_bytes(rows//8,'little'),dtype=np.uint8),bitorder='little')
            arr.append(b)
        arr=np.array(arr)                      # (nOut,rows)
        lo=1<<(k*w); hi=rows>>(k*w+w)
        a=arr.reshape(len(arr),hi,1<<w,lo).transpose(1,3,0,2).reshape(hi*lo,-1)
        return len({r.tobytes() for r in a})
    def mincone(s):
        N=s.N; st=[o for o in s.c.outputs[:s.w] if o>=N]; seen=set()
        while st:
            x=st.pop()
            if x in seen or x<N: continue
            seen.add(x); st+=list(s.c.gates[x-N])
        return seen
