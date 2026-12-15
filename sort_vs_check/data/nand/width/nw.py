"""Common: B2->NAND (lazy polarity), truth tables, verification, kill measurement."""
import json, sys, itertools
sys.setrecursionlimit(10000)

def tts(N):
    T=1<<N; full=(1<<T)-1; ins=[]
    for p in range(N):
        v=0
        for x in range(T):
            if (x>>p)&1: v|=1<<x
        ins.append(v)
    return ins,full

class Nand:
    def __init__(s,N): s.N=N; s.g=[]; s.cache={}
    def nand(s,a,b):
        k=(min(a,b),max(a,b))
        if k in s.cache: return s.cache[k]
        s.g.append((a,b)); w=s.N+len(s.g)-1; s.cache[k]=w; return w

def convert(d):
    N=d['n']*d['w']; C=Nand(N); sig={}
    for i in range(N): sig[i]={True:i}
    def get(w,pol):
        s=sig[w]
        if pol in s: return s[pol]
        o=s[not pol]; r=C.nand(o,o); s[pol]=r; return r
    for gi,(a,b,tt) in enumerate(d['gates']):
        w=N+gi; ones=[(i>>1,i&1) for i in range(4) if tt[i]]
        if len(ones)==1:
            va,vb=ones[0]; x=C.nand(get(a,bool(va)),get(b,bool(vb))); sig[w]={False:x}
        elif len(ones)==3:
            zs=[(i>>1,i&1) for i in range(4) if not tt[i]][0]
            x=C.nand(get(a,bool(zs[0])),get(b,bool(zs[1]))); sig[w]={True:x}
        elif len(ones)==2:
            if tt==[0,1,1,0] or tt==[1,0,0,1]:
                A=get(a,True);B=get(b,True); t=C.nand(A,B); u=C.nand(A,t); v=C.nand(B,t); x=C.nand(u,v)
                sig[w]={True:x} if tt==[0,1,1,0] else {False:x}
            elif tt==[0,0,1,1]: sig[w]=sig[a]
            elif tt==[1,1,0,0]: sig[w]={not p:v for p,v in sig[a].items()}
            elif tt==[0,1,0,1]: sig[w]=sig[b]
            else: sig[w]={not p:v for p,v in sig[b].items()}
        else: raise Exception('const')
    outs=[get(o,True) for o in d['outputs']]
    return C.g,outs

def target(n,w):
    N=n*w; T=1<<N; res=[0]*N
    for x in range(T):
        keys=[sum(((x>>(i*w+j))&1)<<(w-1-j) for j in range(w)) for i in range(n)]
        ks=sorted(keys)
        for i in range(n):
            for j in range(w):
                if (ks[i]>>(w-1-j))&1: res[i*w+j]|=1<<x
    return res

def evalg(N,gates):
    ins,full=tts(N); val=list(ins)
    for a,b in gates: val.append(full^(val[a]&val[b]))
    return val,full

def verify(n,w,gates,outs):
    N=n*w; val,full=evalg(N,gates); t=target(n,w)
    return all(val[o]==t[i] for i,o in enumerate(outs))

def live(N,gates,outs):
    u=set(outs); 
    for gi in range(len(gates)-1,-1,-1):
        if N+gi in u: u.add(gates[gi][0]); u.add(gates[gi][1])
    return u

def compact(N,gates,outs):
    """remove dead gates, dedupe identical functions? only dead removal + exact-dup merging"""
    u=live(N,gates,outs); mp={i:i for i in range(N)}; ng=[]
    for gi,(a,b) in enumerate(gates):
        if N+gi in u:
            mp[N+gi]=N+len(ng); ng.append((mp[a],mp[b]))
    return ng,[mp[o] for o in outs]
