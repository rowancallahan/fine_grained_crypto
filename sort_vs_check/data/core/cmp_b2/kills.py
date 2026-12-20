import sys,re,itertools,collections
def parse(fn,w):
    n=2*w;NT=1<<n
    var=[sum(1<<x for x in range(NT) if (x>>i)&1) for i in range(n)]
    lines=open(fn).read().strip().split('\n')[1:]
    circs=[]
    for L in lines:
        gates=[]
        for m in re.finditer(r'(\d+):(\d+)\((\d+),(\d+)\)',L):
            f,ty,a,b=map(int,m.groups()); gates.append((f,ty,a,b))
        # topo order: build by function ids
        idmap={v:i for i,v in enumerate(var)}
        order=[];rem=list(gates)
        while rem:
            for g in rem:
                if g[2] in idmap and g[3] in idmap:
                    idmap[g[0]]=n+len(order);order.append((idmap[g[2]],idmap[g[3]],g[1]));rem.remove(g);break
            else: raise Exception("cyc")
        circs.append(order)
    return n,circs
def opf(ty,u,v):
    return [u&v,u&(1-v),(1-u)&v,u|v,u^v][ty]
def simulate(n,circ,x,c):
    st={}
    for i in range(n): st[i]=('l',i,0)
    if x is not None: st[x]=('c',c)
    real={}
    for k,(a,b,ty) in enumerate(circ):
        sa,sb=st[a],st[b]
        gid=n+k
        def val(s,y):  # value of input given wire value y of its base; s literal
            return s[1] if s[0]=='c' else y^s[2]
        if sa[0]=='c' and sb[0]=='c':
            st[gid]=('c',opf(ty,sa[1],sb[1]));continue
        if sa[0]!='c' and sb[0]!='c' and sa[1]!=sb[1]:
            real[gid]=(sa[1],sb[1]);st[gid]=('l',gid,0);continue
        # single base
        base=sa[1] if sa[0]!='c' else sb[1]
        def r(y):
            return opf(ty,sa[1] if sa[0]=='c' else y^sa[2], sb[1] if sb[0]=='c' else y^sb[2])
        if r(0)==r(1): st[gid]=('c',r(0))
        else: st[gid]=('l',base,r(0))   # r(y)=y^r(0)
    out=st[n+len(circ)-1]
    if out[0]=='c': return 0
    seen=set();stack=[out[1]]
    while stack:
        g=stack.pop()
        if g in real and g not in seen:
            seen.add(g);stack+=list(real[g])
    return len(seen)
if __name__=="__main__":
    w=int(sys.argv[2]);n,circs=parse(sys.argv[1],w)
    S=len(circs[0]); names=[f"a{i}" for i in range(w)]+[f"b{i}" for i in range(w)]
    print(len(circs),"circuits size",S,"base check", set(simulate(n,c,None,0) for c in circs))
    prof=collections.Counter()
    for c in circs:
        row=tuple(tuple(S-simulate(n,c,x,cc) for cc in (0,1)) for x in range(n))
        prof[row]+=1
    for row,cnt in sorted(prof.items()):
        print(cnt,dict(zip(names,row)))

def verify(n,circ,w):
    # semantic check: evaluate normalized circuit, compare to LE normalized (up to output negation)
    NT=1<<n; ok=True
    for x in range(NT):
        val=[(x>>i)&1 for i in range(n)]
        for (a,b,ty) in circ: val.append(opf(ty,val[a],val[b]))
        A=0;B=0
        for i in range(w): A=A*2+((x>>i)&1); B=B*2+((x>>(w+i))&1)
        if val[-1]!=(1 if A>B else 0): ok=False;break
    return ok
