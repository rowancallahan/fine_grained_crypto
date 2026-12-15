import sys, json, itertools, collections
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import *
D='/home/user/fine_grained_crypto/sort_vs_check/data/nand3/'
def perm_tt(f,N,w,perm):
    """f(x) with key blocks permuted: g(r)=f(r') where key i of r' is key perm[i] of r"""
    g=0
    for r in range(1<<N):
        r2=0
        for i in range(3):
            r2|=((r>>(perm[i]*w))&((1<<w)-1))<<(i*w)
        if (f>>r2)&1: g|=1<<r
    return g
def support(f,N):
    return {i for i in range(N) if cof(f,i,0,N)!=cof(f,i,1,N)}
def classify(c,fix):
    w=c.w; N=c.N; v=c.tts(); F=v[N:]; full=ntt(N)
    atoms={0:'const',full:'const'}
    for k in range(N):
        if k not in fix: atoms[var_tt(N,k)]='lit'
    R=[restrict_fix(f,fix,N) for f in F]
    outs=set(c.outs)
    fixed=set(fix)
    readers=set(); fanin={}
    for k,(a,b) in enumerate(c.gates): fanin[N+k]=(a,b)
    dead=[]; seen={}
    tags={}
    topvars=set(fix)  # for layer peel these are the peeled bits
    symfl={}
    for k,f in enumerate(F):
        wire=N+k
        if R[k] in atoms: dead.append(k)
        else:
            if R[k] in seen: dead.append(k); tags.setdefault(k,[]).append('merge')
            else: seen[R[k]]=k
    deadw={N+k for k in dead}
    for k in dead:
        wire=N+k; t=tags.setdefault(k,[])
        if R[k] in atoms:
            sup=support(F[k],N)
            if sup<=fixed: t.append('topfn')       # function of fixed inputs only
            if any(p in fixed for p in fanin[wire]): t.append('reader')
            if wire in outs: t.append('out')
            if any(wire in fanin.get(o,()) for o in outs if o in fanin and R[o-N] in atoms): t.append('outin')
            t.append('const' if atoms[R[k]]=='const' else 'lit')
    return dead,tags,R,F,fanin,outs
def primary(t):
    for p in ('merge','out','topfn','reader','outin'):
        if p in t: return p
    return 'cascade'
def summarize(c,fix):
    dead,tags,R,F,fanin,outs=classify(c,fix)
    N=c.N; cnt=collections.Counter(primary(tags[k]) for k in dead)
    # symmetric?  invariance under key permutations (swap keys) of the whole function
    w=c.w
    sym=sum(1 for k in dead if all(perm_tt(F[k],N,w,p)==F[k] for p in [(1,0,2),(0,2,1)]))
    return len(dead),dict(cnt),sym
if __name__=='__main__':
    which=sys.argv[1]
    recs=[json.loads(l) for l in open(D+'pool.jsonl')]
    w=int(sys.argv[2])
    cs=[Circ(d['w'],d['gates'],d['outs'],d['mask']) for d in recs if d['w']==w and d['mask']==0]
    m=min(c.size() for c in cs); cs=[c for c in cs if c.size()==m]
    print('w',w,'minimal size',m,'#',len(cs))
    pats={'layer000':{i*w:0 for i in range(3)},'layer111':{i*w:1 for i in range(3)}}
    for i in range(3):
        for vv in (0,1): pats[f'key{i}={vv}']={i*w+j:vv for j in range(w)}
    for name,fix in pats.items():
        if which=='layer' and not name.startswith('layer'): continue
        if which=='key' and not name.startswith('key'): continue
        agg=collections.defaultdict(list); tot=[];symc=[]
        for c in cs:
            n,cnt,sym=summarize(c,fix); tot.append(n); symc.append(sym)
            for p in ('out','topfn','reader','outin','cascade','merge'): agg[p].append(cnt.get(p,0))
        print(name,'dead total min/max',min(tot),max(tot),'| '+' '.join(f'{p}:{min(v)}-{max(v)}' for p,v in agg.items()),'| sym dead',min(symc),max(symc))
