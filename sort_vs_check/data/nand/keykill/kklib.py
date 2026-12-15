"""Key-kill measurement for NAND sorters. Circuit = {n,w,gates:[[a,b],...],outputs:[wire...]}; wire N+g = NAND(a,b)."""
import json, glob, os
def load_machine(d):
    g=[[a,b] for a,b,_ in d['gates']]
    return dict(n=d['n'],w=d['w'],gates=g,outputs=list(d['outputs']))
class C:
    def __init__(s,n,w,gates,outputs):
        s.n,s.w,s.N=n,w,n*w; s.gates=[list(g) for g in gates]; s.outputs=list(outputs)
        N=s.N; s.M=(1<<(1<<N))-1
        s.V=[]
        for p in range(N):
            blk=(1<<(1<<p))-1; period=1<<(p+1); t=0
            # bit p of row index set
            w_=((1<<(1<<p))-1)<<(1<<p)
            r=w_
            sh=period
            while sh<(1<<N):
                r|=r<<sh if False else 0; break
            s.V.append(None)
        rows=1<<N
        for p in range(N):
            unit=(((1<<(1<<p))-1)<<(1<<p))   # one period
            reps=rows>>(p+1); v=0; per=1<<(p+1)
            # build by doubling
            v=unit; L=per
            while L<rows: v|=v<<L; L*=2
            s.V[p]=v
        s.tt=list(s.V)
        for a,b in s.gates: s.tt.append(s.M & ~(s.tt[a]&s.tt[b]))
    def live(s):
        N=s.N; st=list(s.outputs); seen=set()
        while st:
            x=st.pop()
            if x<N or x in seen: continue
            seen.add(x); a,b=s.gates[x-N]; st+= [a,b]
        return sorted(seen)
    def prune(s):
        N=s.N; L=s.live(); m={i:i for i in range(N)}
        for k,x in enumerate(L): m[x]=N+k
        return C(s.n,s.w,[[m[s.gates[x-N][0]],m[s.gates[x-N][1]]] for x in L],[m[o] for o in s.outputs])
    def restrict(s,f,key,c):
        w=s.w; N=s.N
        for j in range(w):
            p=key*w+j; sh=1<<p
            if c==0:
                g=f&~s.V[p]; f=g|(g<<sh)
            else:
                g=f&s.V[p]; f=g|(g>>sh)
        return f
    def atoms(s):
        a=set()
        for v in s.V: a.add(v); a.add(s.M&~v)
        return a
    def classes(s):
        """dict func -> list of live wires (non-atom, non-const)"""
        A=s.atoms(); d={}
        for x in s.live():
            f=s.tt[x]
            if f==0 or f==s.M or f in A: continue
            d.setdefault(f,[]).append(x)
        return d
    def Mval(s): return len(s.classes())
    def kill(s,key,c):
        cl=s.classes(); A=s.atoms(); r=set()
        for f in cl:
            g=s.restrict(f,key,c)
            if g==0 or g==s.M or g in A: continue
            r.add(g)
        return len(cl)-len(r)
    def killtable(s):
        return {(k,c):s.kill(k,c) for k in range(s.n) for c in (0,1)}
    def maxkill(s):
        t=s.killtable(); return max(t.values())
    def sorts(s):
        n,w,N=s.n,s.w,s.N
        import random
        rows=range(1<<N) if N<=12 else random.sample(range(1<<N),4096)
        for x in rows:
            ks=sorted((x>>(i*w))&((1<<w)-1) for i in range(n)) if False else None
        # bit p = i*w+j with j=0 MSB -> key value reversed bits
        for x in rows:
            ks=[]
            for i in range(n):
                v=0
                for j in range(w): v=v*2+((x>>(i*w+j))&1)
                ks.append(v)
            ks.sort()
            exp=[(ks[o]>>(w-1-j))&1 for o in range(n) for j in range(w)]
            got=[(s.tt[o]>>x)&1 for o in s.outputs]
            if exp!=got: return False
        return True
    def dump(s): return dict(n=s.n,w=s.w,gates=s.gates,outputs=s.outputs)
def from_machine_file(f):
    d=json.load(open(f)); return C(d['n'],d['w'],[[a,b] for a,b,_ in d['gates']],d['outputs']).prune()
