"""kill6 analysis: NF, kills at each layer/peel value, classification of dead functions."""
import sys, json, itertools, collections
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from kill6_lib import *
D='/home/user/fine_grained_crypto/sort_vs_check/data/nand2/'

def load(path=D+'kill6_circuits.jsonl'):
    out=[]
    for l in open(path):
        r=json.loads(l); r['c']=Circ(r['w'],r['gates'],r['outs']); out.append(r)
    return out

def gate_funcs(c):
    v=c.tts(); return v[c.N:]

def fixing(c, prefix, pair, layer):
    """prefix: tuple of raw tied bit values for layers 0..layer-1; pair: (vx,vy) at layer."""
    w=c.w; fix={}
    for j,b in enumerate(prefix): fix[j]=b; fix[w+j]=b
    fix[layer]=pair[0]; fix[w+layer]=pair[1]
    return fix

def twisted_prefix(c_mask,w,layer):
    return tuple((c_mask>>(w-1-j))&1 for j in range(layer))

def kills(c, mask):
    """returns dict[(layer,pair)] -> (kill with twisted-zero prefix, min over all tied prefixes)"""
    w=c.w; N=c.N; F=gate_funcs(c); res={}
    nf_cache={}
    def nf(fix):
        k=tuple(sorted(fix.items()))
        if k not in nf_cache: nf_cache[k]=nf_restricted(F,N,fix)[0]
        return nf_cache[k]
    nf0=nf({})
    res['NF']=nf0
    for layer in range(w):
        tp=twisted_prefix(mask,w,layer)
        for pair in ((0,0),(1,1),(0,1),(1,0)):
            def kill_for(prefix):
                base={}
                for j,b in enumerate(prefix): base[j]=b; base[w+j]=b
                return nf(base)-nf(fixing(c,prefix,pair,layer))
            main=kill_for(tp)
            allp=[kill_for(p) for p in itertools.product((0,1),repeat=layer)]
            res[(layer,pair)]=(main,min(allp))
    return res

def swap_xy(tt,N,w):
    """tt with variable 0 and variable w exchanged."""
    out=0
    for r in range(1<<N):
        b0=(r>>0)&1; bw=(r>>w)&1
        r2=(r&~(1|(1<<w)))|(bw)|(b0<<w)
        if (tt>>r2)&1: out|=1<<r
    return out

def classify(c, mask, layer=0, pair=None, prefix=None):
    """Classify dead functions at peel of `layer` with pair (default twisted zeros). Returns dict."""
    w=c.w; N=c.N; v=c.tts(); full=ntt(N)
    pair=pair if pair is not None else (((mask>>(w-1-layer))&1),)*2
    prefix=prefix if prefix is not None else twisted_prefix(mask,w,layer)
    fix=fixing(c,prefix,pair,layer)
    rem,rows=restr_rows(N,fix)
    F=v[N:]; first={}      # function -> first gate wire
    for k,f in enumerate(F): first.setdefault(f,N+k)
    base={}
    for j,b in enumerate(prefix): base[j]=b; base[w+j]=b
    rem0,rows0=restr_rows(N,base)
    # live classes before peel (under prefix) and after
    def classes(rows_,nrem):
        cl={}
        for f in set(F):
            rt=restrict(f,rows_)
            if is_atom(rt,nrem): continue
            cl.setdefault(rt,[]).append(f)
        return cl
    before=classes(rows0,len(rem0)); after=classes(rows,len(rem))
    # dead: original classes (under prefix) whose restricted-after is atom, or merged
    dead=[]; merged=[]
    afterkey={}
    for rt0,fs in before.items():
        # fs: originals with same restriction under prefix (already merged by prefix); representative: fs[0]
        rep=fs[0]; r1=restrict(rep,rows)
        if is_atom(r1,len(rem)): dead.append(rep)
        else: afterkey.setdefault(r1,[]).append(rep)
    for r1,reps in afterkey.items():
        if len(reps)>1: merged.extend(reps[1:])
    x,y=0,w
    outs=[v[o] for o in c.outs]
    topAnd, topOr = v[c.outs[0]], v[c.outs[w]]
    def inputs_of(f):
        k=first[f]-N; return [gate_in(c,v,k,j) for j in (0,1)]
    def gate_in(c,v,k,j): return v[c.gates[k][j]]
    def wire_of(f): return first[f] if f in first else None
    info={'kill':len(dead)+len(merged),'ndead':len(dead),'nmerged':len(merged)}
    # r,s inputs of output gates (function level, ignoring atoms)
    def ins(f):
        if f not in first: return []
        g=c.gates[first[f]-N]; return [v[g[0]],v[g[1]]]
    Rand=[f for f in set(ins(topAnd)) if f in first]; Ror=[f for f in set(ins(topOr)) if f in first]
    # g: first gate (circuit order) non-symmetric in (x,y)
    g=None
    for k,f in enumerate(F):
        if swap_xy(f,N,w)!=f: g=f; break
    X,Y=var_tt(N,x),var_tt(N,y); nX,nY=full&~X,full&~Y
    readers={}
    for k,(a,b) in enumerate(c.gates):
        if a in (x,y) or b in (x,y): readers[F[k]]=True
    consumers_of_T=set()
    for k,(a,b) in enumerate(c.gates):
        if v[a] in (topAnd,topOr) or v[b] in (topAnd,topOr): consumers_of_T.add(F[k])
    def labels(f):
        L=[]
        if f in outs: L.append('T')
        if f==topAnd: L.append('T_min')
        if f==topOr: L.append('T_max')
        if f in Rand: L.append('in_minOut')
        if f in Ror: L.append('in_maxOut')
        if f in readers: L.append('reads_xy')
        if f==nX: L.append('notx')
        if f==nY: L.append('noty')
        if f==g: L.append('g')
        if f in consumers_of_T: L.append('reads_T')
        return L
    info['dead']=[(f,labels(f)) for f in dead]
    info['merged']=[(f,labels(f)) for f in merged]
    info.update(Rand=Rand,Ror=Ror,g=g,topAnd=topAnd,topOr=topOr,nX=nX,nY=nY,F=F,first=first)
    return info

def describe(c, mask=0, layer=0):
    """names for dead functions and their input descriptors."""
    i=classify(c,mask,layer); N=c.N; w=c.w; v=c.tts(); full=ntt(N)
    atom=lambda f: f in (0,full) or f in [var_tt(N,k) for k in range(N)]
    names={}
    X,Y=var_tt(N,0),var_tt(N,w)
    names[X]='x'; names[Y]='y'; names[i['nX']]='~x'; names[i['nY']]='~y'; names[0]='0'; names[full]='1'
    names[i['topAnd']]='Tmin'; names[i['topOr']]='Tmax'
    for f in i['Rand']:
        if not atom(f): names.setdefault(f,'r')
    for k,f in enumerate(sorted(f for f in i['Ror'] if not atom(f))): names.setdefault(f,'p%d'%k)
    if i['g'] is not None: names.setdefault(i['g'],'g')
    nm=lambda f: names.get(f, 'f%d'%(c.N+list(i['F']).index(f)) if f in i['F'] else '?')
    D=[f for f,l in i['dead']]; Dm=[f for f,l in i['merged']]
    desc=[]
    for f in D+Dm:
        k=i['first'][f]-N; a,b=c.gates[k]
        desc.append((nm(f),'dead' if f in D else 'merge',nm(v[a]),nm(v[b])))
    return i,desc,nm

def structure(c, mask=0):
    """layer-0 plain-peel structure sets (function level), twisted zero tie."""
    i=classify(c,mask,0); N=c.N; w=c.w; v=c.tts(); full=ntt(N)
    lits=set(var_tt(N,k) for k in range(N))
    atom=lambda f: f in (0,full) or f in lits
    F=i['F']; first=i['first']
    T={i['topAnd'],i['topOr']}
    Rd=set(f for f in set(i['Rand'])|set(i['Ror']) if not atom(f))
    Readers=set(); ConsT=set(); Rdr={}
    for k,(a,b) in enumerate(c.gates):
        f=F[k]
        if atom(f): continue
        if a in (0,w) or b in (0,w): Readers.add(f)
        if v[a] in T or v[b] in T: ConsT.add(f)
    D=set(f for f,l in i['dead']); M=set(f for f,l in i['merged'])
    return dict(info=i,T=T,Rd=Rd,Readers=Readers,ConsT=ConsT,D=D,M=M)

def propagate(c, vx, vy, prefix_fix=None):
    """constant-propagation closure: set x:=vx,y:=vy (layer 0) [and prefix_fix dict of other inputs]. returns dict wire->const for gates (and inputs)."""
    w=c.w; N=c.N
    cv={}
    if prefix_fix: cv.update(prefix_fix)
    cv[0]=vx; cv[w]=vy
    for k,(a,b) in enumerate(c.gates):
        wi=N+k; ca,cb=cv.get(a),cv.get(b)
        if ca==0 or cb==0: cv[wi]=1
        elif ca==1 and cb==1: cv[wi]=0
    return cv

def roles(c, mask=0, layer=0):
    """dead list with expression-style roles: names for x,y,~x,~y,Tmin,Tmax,r,p,q; others as N(a,b) with a,b known names or '_'."""
    i=classify(c,mask,layer); N=c.N; w=c.w; v=c.tts(); full=ntt(N)
    lits={var_tt(N,k) for k in range(N)}
    atom=lambda f: f in (0,full) or f in lits
    names={var_tt(N,0):'x',var_tt(N,w):'y',i['nX']:'~x',i['nY']:'~y',0:'0',full:'1',i['topAnd']:'Tmin',i['topOr']:'Tmax'}
    for f in sorted(f for f in set(i['Rand']) if not atom(f)): names.setdefault(f,'r')
    for k,f in enumerate(sorted(f for f in set(i['Ror']) if not atom(f))): names.setdefault(f,'p%d'%k)
    expr={}
    D=[f for f,l in i['dead']]+[f for f,l in i['merged']]
    for f in D:
        if f in names: expr[f]=names[f]; continue
        k=i['first'][f]-N; a,b=c.gates[k]
        expr[f]='N(%s,%s)'%(names.get(v[a],'_'),names.get(v[b],'_'))
    return i,names,expr,D
