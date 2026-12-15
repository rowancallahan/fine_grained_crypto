"""Per-bit key-removal kill for NAND sorters. Key k's bits are fixed to 0 MSB first (bit j=0 is MSB).
kill_j = M(S_j) - M(S_{j+1}), S_j = live family with key k's top j bits := 0, M = #distinct non-atom (non-const, non-literal) functions.
Categories per step j (exclusive, priority order):
 D1  class of output min_j (output index j of the rank-0 block) -> constant
 D2,D3 classes of the two fan-ins u,v of that output gate (distinct non-atom classes dying to constant, not D1)
 D4  classes containing a direct reader NAND(x_{k,j}, g) of the bit being fixed, dying (constant 1), not D1-3
 D5  other dying classes (const/atom) containing a gate that consumes a D4-class wire or a wire equal to x_{k,j}/~x_{k,j} in S_j;
     plus merge groups (m-1 kills) containing such a class
 rest_const / rest_atom / rest_merge : everything else
"""
import sys, os, json, glob, random
HERE=os.path.dirname(os.path.abspath(__file__)); ND=os.path.dirname(HERE)
sys.path.insert(0,ND); sys.path.insert(0,os.path.join(ND,'keykill'))
from kklib import C, from_machine_file

class Big(C):
    """C without the (slow, N-bit-wasteful) extras; same truth tables."""
def load_cell(n,w,MM):
    out=[]
    for f in sorted(glob.glob(MM+f'circ_sort_{n}_{w}_*.json')):
        out.append(('mm_'+f.split(f'circ_sort_{n}_{w}_')[1][:-5], from_machine_file(f)))
    for f in sorted(glob.glob(os.path.join(ND,'keykill/out/*.json'))):
        d=json.load(open(f))
        if d['n']==n and d['w']==w: out.append(('kk_'+os.path.basename(f)[:-5],C(d['n'],d['w'],d['gates'],d['outputs']).prune()))
    for f in sorted(glob.glob(os.path.join(ND,'keystep_adv/*.json'))):
        d=json.load(open(f))
        if not isinstance(d,dict) or d.get('n')!=n or d.get('w')!=w: continue
        g=d.get('gate_list') or d.get('gates'); o=d.get('outputs')
        if not o or not isinstance(g,list) or isinstance(g,int): continue
        try: out.append(('ks_'+os.path.basename(f)[:-5],C(n,w,[[a,b] for a,b in g],o).prune()))
        except Exception as e: print('skip',f,e)
    for f in sorted(glob.glob(os.path.join(ND,f'width/out/{n}_{w}__*.txt'))):
        L=open(f).read().split('\n'); o=list(map(int,L[1].split()))
        g=[list(map(int,x.split())) for x in L[2:] if x.strip()]
        out.append(('wd_'+os.path.basename(f)[:-4],C(n,w,g,o).prune()))
    return out

# ---- NAND sorter networks via the 11w-3 comparator in constructions.py
def net_circuit(n,w,net):
    import constructions as K
    c=K.C(n*w); keys=[[i*w+j for j in range(w)] for i in range(n)]
    for (i,j) in net: keys[i],keys[j]=K.sorter2(c,keys[i],keys[j])
    outs=[x for k in keys for x in k]
    return C(n,w,c.g,outs).prune()
NET8_OPT=[(0,1),(2,3),(4,5),(6,7),(0,2),(1,3),(4,6),(5,7),(1,2),(5,6),(0,4),(3,7),(1,5),(2,6),(1,4),(3,6),(2,4),(3,5),(3,4)]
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
def bitonic(n):
    res=[]; k=2
    while k<=n:
        j=k//2
        while j>0:
            for i in range(n):
                l=i^j
                if l>i:
                    res.append((i,l) if (i&k)==0 else (l,i))
            j//=2
        k*=2
    return res
# bitonic gives min-to-larger-index comparators in some; normalise to standard form via sorting check below
def check_net(n,net):
    for x in range(1<<n):
        v=[(x>>i)&1 for i in range(n)]
        for i,j in net:
            if v[i]>v[j]: v[i],v[j]=v[j],v[i]
        if any(v[i]>v[i+1] for i in range(n-1)): return False
    return True
def sorts_random(c,trials=40000,seed=1):
    """bit-parallel random evaluation (64 samples per word) against true sort; plus structured keys (ties, extremes)."""
    import numpy as np
    n,w,N=c.n,c.w,c.N; rng=np.random.default_rng(seed)
    S=trials
    keys=rng.integers(0,1<<w,size=(S,n))
    # structured: half of samples drawn from few distinct values to force ties
    h=S//2; keys[:h]=rng.choice([0,(1<<w)-1,1,(1<<w)-2],size=(h,n))
    exp=np.sort(keys,axis=1)
    val={}
    for i in range(n):
        for j in range(w): val[i*w+j]=((keys[:,i]>>(w-1-j))&1).astype(np.uint8)
    for g,(a,b) in enumerate(c.gates): val[c.N+g]=1-(val[a]&val[b])
    for o in range(n):
        for j in range(w):
            if not (val[c.outputs[o*w+j]]==((exp[:,o]>>(w-1-j))&1)).all(): return False
    return True
def sorts_exh(c):
    import numpy as np
    n,w,N=c.n,c.w,c.N
    x=np.arange(1<<N,dtype=np.uint32)
    keys=np.stack([sum(((x>>(i*w+j))&1)<<(w-1-j) for j in range(w)) for i in range(n)],axis=1)
    exp=np.sort(keys,axis=1)
    val={p:((x>>p)&1).astype(np.uint8) for p in range(N)}
    for g,(a,b) in enumerate(c.gates): val[N+g]=1-(val[a]&val[b])
    for o in range(n):
        for j in range(w):
            if not (val[c.outputs[o*w+j]]==((exp[:,o]>>(w-1-j))&1)).all(): return False
    return True

# ---- analysis
def rbit(c,f,p):  # fix variable p := 0
    g=f&c.nV[p]; return g|(g<<(1<<p))
def analyze(c,k,verbose=False):
    n,w,N=c.n,c.w,c.N
    if not hasattr(c,'nV'): c.nV=[c.M&~v for v in c.V]
    A=c.atoms(); live=c.live(); M=c.M
    img={x:c.tt[x] for x in list(range(N))+live}
    def classes(im):
        d={}
        for x,f in im.items():
            if f==0 or f==M or f in A: continue
            d.setdefault(f,[]).append(x)
        return d
    cl=classes(img); Ms=[len(cl)]; steps=[]
    for j in range(w):
        p=k*w+j
        nimg={x:rbit(c,f,p) for x,f in img.items()}
        ncl=classes(nimg)
        # which classes die / merge
        dead={}; groups={}
        for f,ws in cl.items():
            g=nimg[ws[0]]
            if g==0 or g==M: dead[f]='const'
            elif g in A: dead[f]='atom'
            else: groups.setdefault(g,[]).append(f)
        cat=dict(D1=0,D2=0,D3=0,D4=0,D5=0,rc=0,ra=0,rm=0); used=set()
        ow=c.outputs[j]
        fo=img[ow] if ow in img else None
        def claim(f,key):
            if f in cl and f in dead and f not in used and dead[f]=='const': used.add(f); cat[key]+=1; return True
            return False
        if fo is not None and ow>=N:
            claim(fo,'D1')
            u,v=c.gates[ow-N]
            if u>=N: claim(img[u],'D2')
            if v>=N and v!=u: claim(img[v],'D3')
        xk=k*w+j
        d4=set(); d4w=set()
        for f,ws in cl.items():
            if f in used or f not in dead or dead[f]!='const': continue
            if any(xk in c.gates[x-N] for x in ws): d4.add(f)
        for f in d4: used.add(f); cat['D4']+=1; d4w.update(cl[f])
        lit={c.V[xk],M&~c.V[xk]}
        def d5like(f):
            for x in cl[f]:
                for y in c.gates[x-N]:
                    if y in d4w or img[y] in lit: return True
            return False
        # note: img of fixed-bit literal at level j equals V[xk] unrestricted (bit j still free)
        for f,t in dead.items():
            if f in used: continue
            if d5like(f): cat['D5']+=1
            elif t=='const': cat['rc']+=1
            else: cat['ra']+=1
        for g,fs in groups.items():
            if len(fs)>1:
                key='D5' if any(d5like(f) for f in fs) else 'rm'
                cat[key]+=len(fs)-1
        kill=len(cl)-len(ncl); tot=sum(cat.values())
        assert kill==tot,(kill,tot,cat)
        steps.append((kill,cat)); img=nimg; cl=ncl; Ms.append(len(cl))
    return Ms,steps
