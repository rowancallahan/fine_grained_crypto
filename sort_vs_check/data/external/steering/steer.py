#!/usr/bin/env python3
"""Per-bit loss + steering-function measurement for NAND sorters (n keys, w bits, bit j=0 is MSB).
usage: steer.py n w [S_log2=16]  -> out/cell_n_w.json
Functions are compared on a sample of S inputs (exhaustive when 2^(n*w)<=2^16), 64-bit hashes of bit-packed truth vectors."""
import sys, os, json, time, itertools
import numpy as np
HERE=os.path.dirname(os.path.abspath(__file__)); ND=os.path.join(HERE,'..','..','nand')
sys.path.insert(0,ND); sys.path.insert(0,os.path.join(ND,'bitkill_bucket'))
import constructions as K

# ---------------- circuits
def prune(n,w,gates,outs):
    N=n*w; st=list(outs); seen=set()
    while st:
        x=st.pop()
        if x<N or x in seen: continue
        seen.add(x); st+=gates[x-N][:2]
    L=sorted(seen); m={i:i for i in range(N)}
    for k,x in enumerate(L): m[x]=N+k
    return [[m[gates[x-N][0]],m[gates[x-N][1]]] for x in L],[m[o] for o in outs]
def net_circ(n,w,net):
    c=K.C(n*w); keys=[[i*w+j for j in range(w)] for i in range(n)]
    for (i,j) in net: keys[i],keys[j]=K.sorter2(c,keys[i],keys[j])
    return prune(n,w,[list(g) for g in c.g],[x for k in keys for x in k])
def oem(n):
    res=[]
    def merge(lo,hi,r):
        step=r*2
        if step<hi-lo:
            merge(lo,hi,step); merge(lo+r,hi,step)
            for i in range(lo+r,hi-r,step): res.append((i,i+r))
        else: res.append((lo,lo+r))
    def sort(lo,hi):
        if hi-lo>=1:
            mid=lo+(hi-lo)//2; sort(lo,mid); sort(mid+1,hi); merge(lo,hi,1)
    sort(0,n-1); return res
NETS={3:{'netA':[(0,1),(1,2),(0,1)],'netB':[(0,1),(0,2),(1,2)]},
      4:{'netA':[(0,1),(2,3),(0,2),(1,3),(1,2)],'netB':[(0,1),(1,2),(0,1),(2,3),(1,2),(0,1)]},
      5:{'netA':K.NETS[5],'netB':[(0,3),(1,4),(0,2),(1,3),(0,1),(2,4),(1,2),(3,4),(2,3)]}}
def check_net(n,net):
    for x in range(1<<n):
        v=[(x>>i)&1 for i in range(n)]
        for i,j in net:
            if v[i]>v[j]: v[i],v[j]=v[j],v[i]
        if any(v[i]>v[i+1] for i in range(n-1)): return False
    return True
def circuits(n,w):
    out=[]
    for nm,net in NETS[n].items():
        assert check_net(n,net),(n,nm)
        g,o=net_circ(n,w,net); out.append((nm+f'({len(net)}cmp)',g,o))
    try:
        import bbuild
        for v in ('best','fa'):
            L=bbuild.to_C.__globals__  # noqa
            c=bbuild.bucket(n,w,v); from_ = bbuild.SB.to_nand(c)
            g,o=prune(n,w,[[a,b] for a,b,_ in from_.gates],from_.outputs)
            out.append(('bucket_'+v,g,o))
    except Exception as e: print('bucket skip',e)
    return out

# ---------------- evaluation
def pack(boolmat):  # [S] bool -> uint64 words
    return np.packbits(boolmat.astype(np.uint8),bitorder='little').view(np.uint64)
def make_keys(n,w,S,seed):
    N=n*w
    if N<=16:
        x=np.arange(1<<N,dtype=np.uint64)
        return np.stack([(x>>np.uint64(i*w))&np.uint64((1<<w)-1) for i in range(n)],axis=1).astype(np.int64),True
    rng=np.random.default_rng(seed); K_=np.zeros((S,n),dtype=np.int64)
    q=S//6
    K_[:2*q]=rng.integers(0,1<<w,size=(2*q,n))                       # uniform
    t=rng.integers(0,w+1,size=(2*q,n))                               # prefix-zero depth per key
    K_[2*q:4*q]=rng.integers(0,1<<w,size=(2*q,n))&((1<<(w-t))-1)
    pool=rng.integers(0,1<<w,size=(q,3)); pool[:,0]=rng.choice([0,1,(1<<w)-1],size=q)   # few distinct values
    idx=rng.integers(0,3,size=(q,n)); K_[4*q:5*q]=np.take_along_axis(pool,idx,1)
    base=rng.integers(0,1<<w,size=(S-5*q,1)); K_[5*q:]=np.clip(base+rng.integers(-1,2,size=(S-5*q,n)),0,(1<<w)-1)  # near-equal
    return K_,False
def inputs_packed(keys,n,w):
    return [pack(((keys[:,i]>>(w-1-j))&1).astype(bool)) for i in range(n) for j in range(w)]
class Ev:
    def __init__(s,n,w,gates,outs,words):
        s.n,s.w,s.N=n,w,n*w; s.g=np.array(gates,dtype=np.int64); s.o=outs; s.W=words
        s.A=np.zeros((s.N+len(gates),words),dtype=np.uint64)
    def run(s,inp,force=None):
        A=s.A; N=s.N
        for p in range(N): A[p]=inp[p]
        if force:
            for p,c in force.items(): A[p]=np.uint64(0xFFFFFFFFFFFFFFFF) if c else np.uint64(0)
        g=s.g
        for i in range(len(g)):
            t=A[N+i]; np.bitwise_and(A[g[i,0]],A[g[i,1]],out=t); np.invert(t,out=t)
        return A
RND=None
def hashes(A):
    global RND
    if RND is None or RND.shape[0]!=A.shape[1]: RND=np.random.default_rng(12345).integers(1,2**63,size=A.shape[1],dtype=np.uint64)|np.uint64(1)
    h1=(A*RND).sum(axis=1,dtype=np.uint64); h2=((~A)*RND).sum(axis=1,dtype=np.uint64)
    return h1,h2
def classes(A,N):
    """returns (set of class hashes of non-const non-atom gates, per-wire const flag, per-wire atom flag)"""
    h1,h2=hashes(A)
    lit=set(h1[:N].tolist())|set(h2[:N].tolist())
    z=int(((np.zeros(A.shape[1],dtype=np.uint64))*RND).sum(dtype=np.uint64)); o=int(((~np.zeros(A.shape[1],dtype=np.uint64))*RND).sum(dtype=np.uint64))
    h1l=h1.tolist(); const=[(x==z or x==o) for x in h1l]; atom=[(x in lit) for x in h1l]
    return h1l,h2.tolist(),const,atom

# ---------------- verification
def verify(n,w,gates,outs,exh_limit=24,rand=200000,seed=7):
    N=n*w; chunk=1<<16
    def run(keys):
        ev=Ev(n,w,gates,outs,(len(keys)+63)//64); A=ev.run(inputs_packed(keys,n,w)); exp=np.sort(keys,axis=1)
        for o in range(n):
            for j in range(w):
                if not np.array_equal(A[outs[o*w+j]],pack(((exp[:,o]>>(w-1-j))&1).astype(bool))): return False
        return True
    if N<=exh_limit:
        for st in range(0,1<<N,chunk):
            x=np.arange(st,min(st+chunk,1<<N),dtype=np.uint64)
            keys=np.stack([(x>>np.uint64(i*w))&np.uint64((1<<w)-1) for i in range(n)],axis=1).astype(np.int64)
            if len(keys)%64: return False,'bad chunk'
            if not run(keys): return False,'exhaustive 2^%d'%N
        return True,'exhaustive 2^%d'%N
    S=(rand//64+1)*64; keys,_=make_keys(n,w,S,seed)
    # extra structured: all-equal, two-valued, sorted/reverse
    rng=np.random.default_rng(seed+1); ex=[]
    for _ in range(S//4):
        a,b=rng.integers(0,1<<w,2); ex.append(rng.choice([a,b],size=n))
    keys[:len(ex)]=np.array(ex)
    return run(keys),'random+structured %d samples'%S
# ---------------- measurement
def measure(n,w,gates,outs,Slog=16,seed=1):
    N=n*w; keys,exh=make_keys(n,w,1<<Slog,seed); S=len(keys); words=S//64
    inp=inputs_packed(keys,n,w); ev=Ev(n,w,gates,outs,words); G=len(gates)
    res={'size':G,'S':S,'exhaustive':bool(exh),'keys':[]}
    pos_out={}  # output wire for rank r bit j
    for k in range(n):
        others=[i for i in range(n) if i!=k]; rows=[]
        for j in range(w):
            sh=w-1-j
            m=np.zeros(S,dtype=np.int64)
            for i in others: m+=((keys[:,i]>>sh)==0)
            sel=[pack(m==r) for r in range(n)]
            pre={k*w+t:0 for t in range(j)}; x=k*w+j
            row={'j':j}
            for ctx in ('prefix','free'):
                f0=dict(pre) if ctx=='prefix' else {}
                A=ev.run(inp,f0); B=classes(A,N); Bv=A[N:].copy() if ctx=='prefix' else None
                MB=len({h for h,c,a in zip(B[0][N:],B[2][N:],B[3][N:]) if not c and not a})
                if ctx=='prefix':
                    Bh1,Bh2=B[0][N:],B[1][N:]; Bconst=B[2][N:]; Bat=B[3][N:]
                Rs={}
                for c in (0,1):
                    f=dict(f0); f[x]=c; A=ev.run(inp,f); R=classes(A,N)
                    MR=len({h for h,cc,a in zip(R[0][N:],R[2][N:],R[3][N:]) if not cc and not a})
                    strict=sum(1 for i in range(N,N+G) if R[2][i] and not B[2][i] and not B[3][i])
                    row[f'{ctx}_strict{c}']=strict; row[f'{ctx}_merge{c}']=MB-MR
                    if ctx=='prefix': Rs[c]=A[N:].copy()
                if ctx=='prefix':
                    d=Rs[0]^Rs[1]
                    dep=d.any(axis=1)
                    canon=[min(a,b) for a,b in zip(Bh1,Bh2)]
                    Sj=set(canon[i] for i in range(G) if dep[i])
                    dh1=(d*RND).sum(axis=1,dtype=np.uint64).tolist()
                    selh=[int((s*RND).sum(dtype=np.uint64)) for s in sel]
                    Sp=set(); Spp=set(); realised=set()
                    for i in range(G):
                        if not dep[i]: continue
                        for r in range(n):
                            if dh1[i]==selh[r] and not (sel[r]==0).all(): Sp.add(canon[i]); realised.add(r)
                            if not (d[i]&~sel[r]).any(): Spp.add(canon[i])
                    # outputs: rank r bit j steering exact?
                    ow=outs
                    # rank identity on circuit: out_r[j] = out_r[j]|x=0  OR  (x & m==r)
                    ok=0
                    for r in range(n):
                        dd=Rs[0][outs[r*w+j]-N] if outs[r*w+j]>=N else None
                        # compare against selector on sample: out|x=1 ^ out|x=0
                        o=outs[r*w+j]
                        if o>=N: ok+= int(np.array_equal(Rs[0][o-N]^Rs[1][o-N],sel[r]))
                    row.update(S=len(Sj),Sp=len(Sp),Spp=len(Spp),sel_realised=len(realised),out_exact=ok,
                               sel_nonempty=sum(1 for s in sel if s.any()))
            rows.append(row)
        res['keys'].append(rows)
    return res

if __name__=='__main__':
    n,w=int(sys.argv[1]),int(sys.argv[2]); Slog=int(sys.argv[3]) if len(sys.argv)>3 else 16
    os.makedirs(os.path.join(HERE,'out'),exist_ok=True); out={'n':n,'w':w,'circuits':{}}
    for nm,g,o in circuits(n,w):
        t=time.time(); ok,how=verify(n,w,g,o); print(n,w,nm,len(g),'verify',ok,how,flush=True)
        r=measure(n,w,g,o,Slog); r['verified']=bool(ok if not isinstance(ok,tuple) else ok[0]); r['verify_how']=how
        out['circuits'][nm]=r; print('  measured',time.time()-t,flush=True)
        json.dump(out,open(os.path.join(HERE,'out',f'cell_{n}_{w}.json'),'w'))
