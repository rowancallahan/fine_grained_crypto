"""kill6 library: NAND two-key sorter circuits as truth-table ints, verification, cleaning, NF/kill."""
import itertools, json

def ntt(N): return (1<<(1<<N))-1
_vt={}
def var_tt(N, i):
    if (N,i) in _vt: return _vt[N,i]
    R=1<<N; t=0
    for r in range(R):
        if (r>>i)&1: t|=1<<r
    _vt[N,i]=t; return t

def spec_out(w, m=0):
    """target tts of 2-key sorter, order twisted by xor mask m on inputs and outputs (m=0: plain)."""
    N=2*w; R=1<<N; T=[0]*N
    for r in range(R):
        a=sum(((r>>j)&1)<<(w-1-j) for j in range(w))^m; b=sum(((r>>(w+j))&1)<<(w-1-j) for j in range(w))^m
        mn,mx=min(a,b)^m,max(a,b)^m
        for j in range(w):
            if (mn>>(w-1-j))&1: T[j]|=1<<r
            if (mx>>(w-1-j))&1: T[w+j]|=1<<r
    return T

class Circ:
    def __init__(s, w, gates, outs):
        s.w=w; s.N=2*w; s.gates=[tuple(g) for g in gates]; s.outs=list(outs)
    def tts(s):
        N=s.N; full=ntt(N); v=[var_tt(N,i) for i in range(N)]
        for u,x in s.gates: v.append(full & ~(v[u]&v[x]))
        return v
    def verify(s, m=0):
        T=spec_out(s.w,m); v=s.tts()
        return all(v[o]==t for o,t in zip(s.outs,T))
    def clean(s, dedupe=True):
        N=s.N; full=ntt(N)
        nv=[var_tt(N,i) for i in range(N)]
        rep={nv[i]:i for i in range(N)}
        mp=list(range(N)); ng=[]
        for (u,x) in s.gates:
            u2,x2=mp[u],mp[x]; f=full & ~(nv[u2]&nv[x2])
            if dedupe and f in rep: mp.append(rep[f]); continue
            ng.append((min(u2,x2),max(u2,x2))); nv.append(f); mp.append(len(nv)-1); rep.setdefault(f,len(nv)-1)
        outs=[mp[o] for o in s.outs]
        need=set(o for o in outs if o>=N); st=list(need)
        while st:
            k=st.pop()
            for p in ng[k-N]:
                if p>=N and p not in need: need.add(p); st.append(p)
        keep=sorted(need); idx={k:N+i for i,k in enumerate(keep)}
        for i in range(N): idx[i]=i
        g2=[(idx[ng[k-N][0]],idx[ng[k-N][1]]) for k in keep]
        return Circ(s.w,[tuple(sorted(g)) for g in g2],[idx[o] for o in outs])
    def key(s):
        v=s.tts(); return (tuple(sorted(set(v[s.N:]))),tuple(v[o] for o in s.outs))
    def to_json(s): return {'w':s.w,'gates':[list(g) for g in s.gates],'outs':s.outs}

def masked(c, m):
    """inputs xored with mask m (key bit j <-> bit w-1-j of m) and outputs too -> sorter of twisted order."""
    w=c.w; N=c.N; gates=[]; inv={}
    def new(u,v): gates.append((min(u,v),max(u,v))); return N+len(gates)-1
    def lit(i):
        j=i%w
        if (m>>(w-1-j))&1:
            if i not in inv: inv[i]=new(i,i)
            return inv[i]
        return i
    mp=[lit(i) for i in range(N)]
    for (u,x) in c.gates: mp.append(new(mp[u],mp[x]))
    outs=[]
    for k,o in enumerate(c.outs):
        j=k%w; ow=mp[o]
        if (m>>(w-1-j))&1: ow=new(ow,ow)
        outs.append(ow)
    return Circ(w,gates,outs)

class Builder:
    def __init__(s,w):
        s.w=w; s.N=2*w; s.gates=[]; s.f=[var_tt(s.N,i) for i in range(s.N)]; s.full=ntt(s.N); s.rep={f:i for i,f in enumerate(s.f)}
    def nand(s,a,b):
        f=s.full & ~(s.f[a]&s.f[b])
        if f in s.rep: return s.rep[f]
        s.gates.append((min(a,b),max(a,b))); s.f.append(f); s.rep[f]=len(s.f)-1; return len(s.f)-1
    def inv(s,a): return s.nand(a,a)
    def b2(s,a,b,tt,conv):
        val=lambda va,vb: tt[conv(va,vb)]
        ones=[(va,vb) for va in (0,1) for vb in (0,1) if val(va,vb)]
        n1=len(ones)
        lit=lambda wire,p: wire if p==1 else s.inv(wire)
        if n1 in (0,4): raise ValueError('const')
        if n1==2:
            if ones==[(1,0),(1,1)]: return a
            if ones==[(0,0),(0,1)]: return s.inv(a)
            if ones==[(0,1),(1,1)]: return b
            if ones==[(0,0),(1,0)]: return s.inv(b)
            xor = ones==[(0,1),(1,0)]
            g=s.nand(a,b); x=s.nand(s.nand(a,g),s.nand(b,g))
            return x if xor else s.inv(x)
        if n1==1:
            (pa,pb),=ones; return s.inv(s.nand(lit(a,pa),lit(b,pb)))
        zero=[(va,vb) for va in (0,1) for vb in (0,1) if not val(va,vb)][0]
        return s.nand(lit(a,zero[0]),lit(b,zero[1]))

def from_b2(w, gates, outs, conv):
    b=Builder(w); mp=list(range(2*w))
    for (u,x,tt) in gates: mp.append(b.b2(mp[u],mp[x],tt,conv))
    return Circ(w,b.gates,[mp[o] for o in outs])

CONVS={'a2+b':lambda va,vb: 2*va+vb,'a+2b':lambda va,vb: va+2*vb}

def restr_rows(N, fix):
    rem=[i for i in range(N) if i not in fix]; base=sum(b<<i for i,b in fix.items()); rows=[]
    for t in range(1<<len(rem)):
        r=base
        for k,i in enumerate(rem):
            if (t>>k)&1: r|=1<<i
        rows.append(r)
    return rem, rows

def restrict(tt, rows):
    t=0
    for k,r in enumerate(rows):
        if (tt>>r)&1: t|=1<<k
    return t

def is_atom(rt, nrem):
    full=(1<<(1<<nrem))-1
    if rt==0 or rt==full: return True
    for k in range(nrem):
        if rt==var_tt(nrem,k): return True
    return False

def nf_restricted(funcs, N, fix):
    rem,rows=restr_rows(N,fix); cls={}
    for f in set(funcs):
        rt=restrict(f,rows)
        if is_atom(rt,len(rem)): continue
        cls.setdefault(rt,[]).append(f)
    return len(cls), cls
