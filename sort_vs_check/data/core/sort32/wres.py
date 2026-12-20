"""SORT(3,2) size reduction by window resynthesis with care sets (satisfiability don't-cares).
Circuit: inputs 0..5 (var = level*3+key, level 0 = top), gates (a,b,tt4) with tt4[2*va+vb], outputs = node ids, exact.
A window W (connected gate set, <= K gates, <= L leaves) is replaced by a minimum exact circuit for its externally
used nodes, as functions of its leaves, required only on the leaf patterns that occur. usage: wres.py seed T [start.json]"""
import sys, json, random, time, itertools
from pysat.solvers import Cadical153, Glucose4
from pysat.formula import IDPool
from pysat.card import CardEnc
M=6; ROWS=64; BUDGET=30000; ODC=0.3; REL=0.5
def sort_outs():
    outs=[]
    for l in range(2):
        for k in range(3):
            t=0
            for r in range(ROWS):
                keys=sorted(sum(((r>>(L*3+j))&1)<<(1-L) for L in range(2)) for j in range(3))
                if (keys[k]>>(1-l))&1: t|=1<<r
            outs.append(t)
    return outs
OUTS=sort_outs()
def evalc(gates):
    v=[sum(1<<r for r in range(ROWS) if (r>>i)&1) for i in range(M)]
    F=(1<<ROWS)-1
    for a,b,tt in gates:
        x,y=v[a],v[b]; t=0
        for va in (0,1):
            for vb in (0,1):
                if tt[2*va+vb]: t|=(x if va else ~x)&(y if vb else ~y)
        v.append(t&F)
    return v
def check(c):
    gates,outs=c; v=evalc(gates); return all(v[o]==t for o,t in zip(outs,OUTS))
def exact(nl, pats, req, maxg, tl, forb=None):
    """min-gate exact circuit on nl leaves; pats = list of leaf tuples; req[j][p] = required value. returns (gates,outmap) or None"""
    NE=len(req); req0=req
    for G in range(0,maxg+1):
        req=req0
        P=IDPool(); V=lambda *x:P.id(x); cl=[]
        val=lambda p,x: V('v',p,x)
        for p,pt in enumerate(pats):
            for i in range(nl): cl.append([val(p,i)] if pt[i] else [-val(p,i)])
        for g in range(G):
            x=nl+g; pairs=[(a,b) for b in range(x) for a in range(b)]
            sel=[V('s',x,a,b) for a,b in pairs]
            if not sel: break
            cl+=CardEnc.equals(sel,1,vpool=P).clauses
            for (a,b),s in zip(pairs,sel):
                for p in range(len(pats)):
                    for va in (0,1):
                        for vb in (0,1):
                            A=val(p,a) if va else -val(p,a); B=val(p,b) if vb else -val(p,b); f=V('f',x,2*va+vb)
                            cl.append([-s,-A,-B,-f,val(p,x)]); cl.append([-s,-A,-B,f,-val(p,x)])
        else:
            nodes=nl+G
            if forb is not None:
                for j in range(len(req)):
                    o=[V('o',j,x) for x in range(nodes)]; cl+=CardEnc.equals(o,1,vpool=P).clauses
                    for x in range(nodes):
                        for p in range(len(pats)):
                            y=V('y',j,p); cl.append([-o[x],-y,val(p,x)]); cl.append([-o[x],y,-val(p,x)])
                for p,fs in enumerate(forb):
                    for tup in fs: cl.append([(-V('y',j,p) if b else V('y',j,p)) for j,b in enumerate(tup)])
                req=[]
            for j,rq in enumerate(req):
                o=[V('o',j,x) for x in range(nodes)]; cl+=CardEnc.equals(o,1,vpool=P).clauses
                for x in range(nodes):
                    for p in range(len(pats)):
                        if rq[p] is not None: cl.append([-o[x], val(p,x) if rq[p] else -val(p,x)])
            S=Glucose4(bootstrap_with=cl); S.conf_budget(BUDGET); ok=S.solve_limited()
            if ok is None: S.delete(); return None
            if ok:
                m=set(l for l in S.get_model() if l>0); gates=[]
                for g in range(G):
                    x=nl+g; ab=[(a,b) for b in range(x) for a in range(b) if V('s',x,a,b) in m][0]
                    gates.append((ab[0],ab[1],[int(V('f',x,k) in m) for k in range(4)]))
                om=[[x for x in range(nodes) if V('o',j,x) in m][0] for j in range(NE)]
                S.delete(); return gates,om
            S.delete()
    return None
def step(c, rnd, K, L, allow_equal):
    gates,outs=c; n=len(gates); v=evalc(gates)
    readers={i:[] for i in range(M+n)}
    for g,(a,b,_) in enumerate(gates): readers[a].append(M+g); readers[b].append(M+g)
    W={M+rnd.randrange(n)}
    for _ in range(4*K):
        if len(W)>=K: break
        x=rnd.choice(sorted(W)); g=gates[x-M]
        nb=[y for y in (g[0],g[1]) if y>=M]+readers[x]
        if nb: W.add(rnd.choice(nb))
    leaves=sorted({y for x in W for y in gates[x-M][:2] if y not in W})
    if len(leaves)>L: return c,False
    ext=sorted({x for x in W if x in outs or any(r not in W for r in readers[x])})
    care=[(1<<ROWS)-1]*len(ext)
    if rnd.random()<ODC:   # per-node observability: row r is a don't-care for x if flipping x alone keeps all outputs
        for j,x in enumerate(ext):
            if x in outs: continue
            vv=list(v); vv[x]=~v[x]&((1<<ROWS)-1)
            for g,(a,b,tt) in enumerate(gates):
                y=M+g
                if y<=x: continue
                p,q=vv[a],vv[b]; t=0
                for va in (0,1):
                    for vb in (0,1):
                        if tt[2*va+vb]: t|=(p if va else ~p)&(q if vb else ~q)
                vv[y]=t&((1<<ROWS)-1)
            diff=0
            for o in outs: diff|=vv[o]^v[o]
            care[j]=diff
    pats={}
    for r in range(ROWS):
        pt=tuple((v[y]>>r)&1 for y in leaves)
        cur=pats.setdefault(pt,[None]*len(ext))
        for j,x in enumerate(ext):
            if (care[j]>>r)&1: cur[j]=(v[x]>>r)&1
    P=list(pats); req=[[pats[p][j] for p in P] for j in range(len(ext))]
    forb=None
    if rnd.random()<REL and len(ext)<=5:
        F=(1<<ROWS)-1; Wset=W; allowed={}
        for tup in itertools.product((0,1),repeat=len(ext)):
            vv=list(v)
            for j,x in enumerate(ext): vv[x]=F if tup[j] else 0
            for g,(a,b,tt) in enumerate(gates):
                y=M+g
                if y in Wset: continue
                p_,q_=vv[a],vv[b]; t=0
                for va in (0,1):
                    for vb in (0,1):
                        if tt[2*va+vb]: t|=(p_ if va else ~p_)&(q_ if vb else ~q_)
                vv[y]=t&F
            bad=0
            for o,tv in zip(outs,OUTS): bad|=vv[o]^tv
            allowed[tup]=~bad&F
        rowsof={}
        for r in range(ROWS): rowsof.setdefault(tuple((v[y]>>r)&1 for y in leaves),[]).append(r)
        forb=[[tup for tup,okm in allowed.items() if any(not (okm>>r)&1 for r in rowsof[p])] for p in P]
    tgt=len(W)-(0 if allow_equal else 1)
    res=exact(len(leaves),P,req,tgt,30,forb)
    if res is None: return c,False
    ng,om=res
    # rebuild: new node ids; topological order by DFS
    # node naming: ('o',i) original, ('n',j) new gate
    newdef={('n',j):(a,b,tt) for j,(a,b,tt) in enumerate(ng)}
    def leafname(i): return ('o',leaves[i])
    def nm(x): return leafname(x) if x<len(leaves) else ('n',x-len(leaves))
    for j,(a,b,tt) in enumerate(ng): newdef[('n',j)]=(nm(a),nm(b),tt)
    rep={x:nm(om[j]) for j,x in enumerate(ext)}
    def ref(y): return rep.get(y,('o',y))
    defs=dict(newdef)
    for g,(a,b,tt) in enumerate(gates):
        x=M+g
        if x in W: continue
        defs[('o',x)]=(ref(a),ref(b),tt)
    order={('o',i):i for i in range(M)}; out=[]; state={}
    def visit(u):
        if u in order: return True
        if state.get(u)==1: return False
        state[u]=1; a,b,tt=defs[u]
        if not (visit(a) and visit(b)): return False
        order[u]=M+len(out); out.append(u); state[u]=2; return True
    newouts=[ref(o) for o in outs]
    for u in newouts:
        if not visit(u): return c,False
    g2=[(order[defs[u][0]],order[defs[u][1]],defs[u][2]) for u in out]
    nc=(g2,[order[u] for u in newouts])
    # outputs given by a leaf/input are fine; drop dead gates automatically by DFS (only reachable kept)
    if not check(nc): return c,False
    return nc, len(g2)<n or (allow_equal and len(g2)<=n)
def load_json(fn):
    d=json.load(open(fn)); w=d['w']; perm=[(i%w)*3+i//w for i in range(M)]
    mp=lambda a: perm[a] if a<M else a
    gates=[(mp(a),mp(b),tt) for a,b,tt in d['gates']]
    outs=[d['outputs'][k*w+l] for l in range(w) for k in range(3)]
    outs=[mp(o) for o in outs]; c=(gates,outs); assert check(c); return c
def save_json(c,fn):
    gates,outs=c; inv={(i%2)*3+i//2:i for i in range(M)}   # our var -> json key-major var
    mp=lambda a: inv[a] if a<M else a
    js={'kind':'sort','n':3,'w':2,'size':len(gates),'gates':[[mp(a),mp(b),list(tt)] for a,b,tt in gates],
        'outputs':[mp(outs[l*3+k]) for k in range(3) for l in range(2)]}
    json.dump(js,open(fn,'w'))
if __name__=='__main__':
    seed,T=int(sys.argv[1]),float(sys.argv[2]); rnd=random.Random(seed)
    c=load_json(sys.argv[3] if len(sys.argv)>3 else '../../machine/circuits/sort_3_2.json')
    best=len(c[0]); t0=time.time(); it=0
    print('start',best,flush=True)
    while time.time()-t0<T:
        it+=1; K=rnd.choice([4,5,6,7,8,9]); L=rnd.choice([4,5,6,7])
        c2,ok=step(c,rnd,K,L,allow_equal=rnd.random()<0.5)
        if ok: c=c2
        if it%100==0: print(f"  it{it} {time.time()-t0:.0f}s size {len(c[0])}",flush=True)
        if len(c[0])<best:
            best=len(c[0]); print(f'{time.time()-t0:.0f}s it{it} size {best}',flush=True); save_json(c,f'wres_{seed}_{best}.json')
    print('final',best,'iters',it)
