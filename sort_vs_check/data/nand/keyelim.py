import json, sys, itertools
import os
M=os.environ.get('MACHINE_CIRCUITS','data/machine/circuits/')

def tts(N):
    # truth tables over 2^N points as ints
    T=1<<N; full=(1<<T)-1
    ins=[]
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
    N=d['n']*d['w']; C=Nand(N)
    sig={}  # b2 wire -> {pol: nandwire}  pol True means value = f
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
            elif tt==[0,0,1,1]: sig[w]=sig[a]   # a
            elif tt==[1,1,0,0]: sig[w]={not p:v for p,v in sig[a].items()}
            elif tt==[0,1,0,1]: sig[w]=sig[b]
            else: sig[w]={not p:v for p,v in sig[b].items()}
        else: raise Exception('const')
    outs=[get(o,True) for o in d['outputs']]
    return C,outs

def evalC(C,N,outs=None):
    ins,full=tts(N)
    val=list(ins)
    for a,b in C.g: val.append(full^(val[a]&val[b]))
    return val,full

def main():
    N=None
    for f in sys.argv[1:]:
        d=json.load(open(M+f)); n,w=d['n'],d['w']; N=n*w
        C,outs=convert(d)
        val,full=evalC(C,N)
        # verify sorter on all inputs
        ok=True
        for x in range(1<<N):
            keys=[sum(((x>>(i*w+j))&1)<<(w-1-j) for j in range(w)) for i in range(n)]
            ks=sorted(keys)
            y=0
            for i in range(n):
                for j in range(w):
                    if (val[outs[i*w+j]]>>x)&1: y|=1<<(i*w+j)
            exp=0
            for i in range(n):
                for j in range(w):
                    if (ks[i]>>(w-1-j))&1: exp|=1<<(i*w+j)
            if y!=exp: ok=False;break
        gates=len(C.g)
        def funcs(vl,skip):
            return {v for v in vl if v!=0 and v!=full and v not in skip}
        inset=set(val[:N])
        F0=funcs(val[N:],inset)
        res=[]
        T=1<<N
        for k in range(n):
            for c in (0,1):
                # restrict key k bits to c
                idx=[ (x if True else 0) for x in range(T)]
                # new val: evaluate with inputs of key k replaced by const
                ins,full2=tts(N)
                ins2=list(ins)
                for j in range(w): ins2[k*w+j]= full if c else 0
                v2=list(ins2)
                for a,b in C.g: v2.append(full^(v2[a]&v2[b]))
                inset2={v for v in ins2 if v not in (0,full)}
                F1=funcs(v2[N:],inset2)
                # equivalent: functions modulo complement
                nc=lambda S:len({min(v,full^v) for v in S})
                res.append((k,c,len(F0)-len(F1), nc(F0)-nc(F1)))
        best=max(res,key=lambda r:r[2]); worst=min(res,key=lambda r:r[2])
        print(f"n={n} w={w} ok={ok} gates={gates} distinctF={len(F0)} classes={len({min(v,full^v) for v in F0})} ",
              "elim(func) min/max=%d/%d"%(worst[2],best[2]), "elim(class) min/max=%d/%d"%(min(r[3] for r in res),max(r[3] for r in res)),
              "5w-1=%d 2w=%d"%(5*w-1,2*w), flush=True)
main()
