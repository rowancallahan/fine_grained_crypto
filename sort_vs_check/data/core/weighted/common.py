"""shared helpers. Row r: bit i of r = input i, input index i = level*3 + key (level 0 = top bit)."""
import json, pickle, itertools
N=3
PK='/tmp/claude-0/s/601994350410/scratchpad/weighted/'
def nv(w): return N*w
def full(m): return (1<<(1<<m))-1
def invars(m): return [sum(1<<r for r in range(1<<m) if (r>>i)&1) for i in range(m)]
def norm(x,m): return (~x&full(m)) if x&1 else x
def sort_outs(w):
    m=nv(w); outs=[0]*m
    for r in range(1<<m):
        keys=[sum(((r>>(l*N+k))&1)<<(w-1-l) for l in range(w)) for k in range(N)]
        s=sorted(keys)
        for l in range(w):
            for k in range(N):
                if (s[k]>>(w-1-l))&1: outs[l*N+k]|=1<<r
    return outs
def family(tts,m):
    triv={0}|set(invars(m)); return frozenset(c for c in (norm(t,m) for t in tts) if c not in triv)
def has_sort(fam,w):
    m=nv(w); return all(norm(o,m) in fam for o in sort_outs(w))
def restrict(fam,m,fix):
    """fix: dict var->0/1; returns family on remaining vars (order kept)"""
    keep=[i for i in range(m) if i not in fix]; mm=len(keep)
    base=sum(1<<i for i,v in fix.items() if v)
    rows=[base|sum(1<<keep[j] for j in range(mm) if (r>>j)&1) for r in range(1<<mm)]
    out=[]
    for t in fam: out.append(sum(1<<r for r,fr in enumerate(rows) if (t>>fr)&1))
    return family(out,mm)
def top_ties(fam,w):
    m=nv(w); return [restrict(fam,m,{0:c,1:c,2:c}) for c in (0,1)]
def eval_gates(m,gates):
    """gates: (a,b,tt4) with tt4[2*va+vb]; returns list of all node tts"""
    v=invars(m); F=full(m)
    for a,b,tt in gates:
        x,y=v[a],v[b]; t=0
        for va in (0,1):
            for vb in (0,1):
                if tt[2*va+vb]: t|=(x if va else ~x)&(y if vb else ~y)
        v.append(t&F)
    return v
def save(name,obj):
    import os; os.makedirs(PK,exist_ok=True); pickle.dump(obj,open(PK+name+'.pkl','wb'))
def load(name): return pickle.load(open(PK+name+'.pkl','rb'))
