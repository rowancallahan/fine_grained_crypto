import itertools,sys
FULL=255
def norm(f): return f^FULL if f&1 else f
TR={0,255,0xAA,0x55,0xCC,0x33,0xF0,0x0F}
def triv(f): return f in TR
atoms=[0xAA,0xCC,0xF0]
def ops(f,g):
    r=set()
    for a in (f,f^FULL):
        for b in (g,g^FULL):
            r.add(norm(a&b))
    r.add(norm(f^g)); 
    return {x for x in r if not triv(x)}
def fams(targets,size):
    targets={norm(t) for t in targets if not triv(t)}
    res=set()
    def dfs(cls,k):
        W=atoms+list(cls)
        if targets<=set(cls):
            res.add(frozenset(cls)) if len(cls)==size else None
        if len(cls)==size: return
        cand=set()
        for i in range(len(W)):
            for j in range(i+1,len(W)):
                cand|=ops(W[i],W[j])
        cand-=set(cls)
        for c in cand: dfs(cls+[c],k+1)
    dfs([],0)
    return res
def restrict(t,c):
    outs=[]
    for k in range(4):
        pass
def sort_out(a0,a1,b0,b1):
    a=2*a0+a1;b=2*b0+b1;mn,mx=min(a,b),max(a,b);return (mn>>1,mx>>1,mn&1,mx&1)
def rt(t,c):
    free=[i for i in range(4) if i!=t]
    outs=[]
    for k in range(4):
        tb=0
        for m in range(8):
            z=[0]*4;z[t]=c
            for j,i in enumerate(free): z[i]=(m>>j)&1
            tb|=sort_out(*z)[k]<<m
        outs.append(tb)
    return outs
for c in (0,1):
    o=rt(0,c); tg=[o[2],o[3]]
    F=fams(tg,4)
    print("a0:=",c,"targets",[hex(x) for x in tg],"num 4-class families",len(F))
    for f in list(F)[:5]: print(sorted(hex(x) for x in f))
