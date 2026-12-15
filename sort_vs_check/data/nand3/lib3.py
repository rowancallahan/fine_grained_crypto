"""nand3 library: NAND 3-key sorters as truth-table ints; verify, clean, mask, B2->NAND, kill."""
import itertools, json, sys
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from kill6_lib import ntt, var_tt

NK=3
def spec3(w, m=0):
    N=NK*w; R=1<<N; T=[0]*N
    for r in range(R):
        a=[sum(((r>>(i*w+j))&1)<<(w-1-j) for j in range(w))^m for i in range(NK)]
        s=sorted(a)
        for i in range(NK):
            o=s[i]^m
            for j in range(w):
                if (o>>(w-1-j))&1: T[i*w+j]|=1<<r
    return T
_spec={}
def spec(w,m):
    if (w,m) not in _spec: _spec[w,m]=spec3(w,m)
    return _spec[w,m]

class Circ:
    def __init__(s,w,gates,outs,mask=0):
        s.w=w; s.N=NK*w; s.gates=[tuple(g) for g in gates]; s.outs=list(outs); s.mask=mask
    def tts(s):
        N=s.N; full=ntt(N); v=[var_tt(N,i) for i in range(N)]
        for u,x in s.gates: v.append(full & ~(v[u]&v[x]))
        return v
    def verify(s,m=None):
        m=s.mask if m is None else m
        T=spec(s.w,m); v=s.tts()
        return len(s.outs)==s.N and all(v[o]==t for o,t in zip(s.outs,T))
    def clean(s):
        """merge gates with identical functions, drop gates equal to positive input literals/consts? (literals kept as input wires),
        drop dead gates. NOTE constants are not produced by optimal circuits; we keep a gate if const (shouldn't happen)."""
        N=s.N; full=ntt(N)
        nv=[var_tt(N,i) for i in range(N)]; rep={nv[i]:i for i in range(N)}
        mp=list(range(N)); ng=[]
        for (u,x) in s.gates:
            u2,x2=mp[u],mp[x]; f=full & ~(nv[u2]&nv[x2])
            if f in rep: mp.append(rep[f]); continue
            ng.append((min(u2,x2),max(u2,x2))); nv.append(f); mp.append(len(nv)-1); rep[f]=len(nv)-1
        outs=[mp[o] for o in s.outs]
        need=set(o for o in outs if o>=N); st=list(need)
        while st:
            k=st.pop()
            for p in ng[k-N]:
                if p>=N and p not in need: need.add(p); st.append(p)
        keep=sorted(need); idx={k:N+i for i,k in enumerate(keep)}
        for i in range(N): idx[i]=i
        g2=[(idx[ng[k-N][0]],idx[ng[k-N][1]]) for k in keep]
        return Circ(s.w,[tuple(sorted(g)) for g in g2],[idx[o] for o in outs],s.mask)
    def size(s): return len(s.gates)
    def key(s):
        v=s.tts(); return (s.mask,tuple(sorted(v[s.N:])),tuple(v[o] for o in s.outs))
    def to_json(s): return {'w':s.w,'mask':s.mask,'gates':[list(g) for g in s.gates],'outs':s.outs}

def masked(c,m):
    """c sorts in twisted order c.mask. Return circuit sorting in twisted order c.mask^m by xoring inputs/outputs with m."""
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
    return Circ(w,gates,outs,c.mask^m)

class Builder:
    def __init__(s,w):
        s.w=w; s.N=NK*w; s.gates=[]; s.f=[var_tt(s.N,i) for i in range(s.N)]; s.full=ntt(s.N); s.rep={f:i for i,f in enumerate(s.f)}
    def nand(s,a,b):
        f=s.full & ~(s.f[a]&s.f[b])
        if f in s.rep: return s.rep[f]
        s.gates.append((min(a,b),max(a,b))); s.f.append(f); s.rep[f]=len(s.f)-1; return len(s.f)-1
    def inv(s,a): return s.nand(a,a)
    def b2(s,a,b,tt):
        val=lambda va,vb: tt[2*va+vb]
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

def from_b2(w,gates,outs):
    b=Builder(w); mp=list(range(NK*w))
    for (u,x,tt) in gates: mp.append(b.b2(mp[u],mp[x],tt))
    return Circ(w,b.gates,[mp[o] for o in outs],0)

# ---------- restriction / kill ----------
def cof(f,i,b,N):
    V=var_tt(N,i); sh=1<<i
    if b: g=f&V; return g|(g>>sh)
    g=f&~V&ntt(N); return g|(g<<sh)
def restrict_fix(f,fix,N):
    for i,b in fix.items(): f=cof(f,i,b,N)
    return f
def nf_fix(F,N,fix):
    """number of distinct restricted gate functions that are non-constant and not positive literals of free vars"""
    full=ntt(N); atoms={0,full}|{var_tt(N,k) for k in range(N) if k not in fix}
    return len({r for r in (restrict_fix(f,fix,N) for f in set(F)) if r not in atoms})
def gate_funcs(c): return c.tts()[c.N:]
