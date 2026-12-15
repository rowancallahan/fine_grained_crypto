"""Anneal a NAND sorter to minimise max over (key,side) of key kill. usage: anneal_kk.py n w seedfile seconds seed out.json"""
import sys, json, random, time, math
from kklib import *
def run(c0, secs, rng, spare=10, W=0.02):
    N=c0.N; n,w=c0.n,c0.w
    T=[c0.tt[o] for o in c0.outputs]
    gates=[list(g) for g in c0.gates]
    for _ in range(spare):
        k=N+len(gates); gates.append([rng.randrange(k),rng.randrange(k)])
    outs=list(c0.outputs)
    def mk(gs,os): return C(n,w,gs,os)
    def score(c):
        cl=c.classes(); A=c.atoms()
        # kill table inline
        mx=0
        for k in range(n):
            for s in (0,1):
                r=set()
                for f in cl:
                    g=c.restrict(f,k,s)
                    if g==0 or g==c.M or g in A: continue
                    r.add(g)
                mx=max(mx,len(cl)-len(r))
        return mx,len(cl)
    cur=mk(gates,outs); sc=score(cur); best=(sc,[list(g) for g in gates],list(outs))
    t0=time.time(); it=0
    while time.time()-t0<secs:
        it+=1
        ng=[list(g) for g in gates]
        mv=rng.random()
        g=rng.randrange(len(ng)); lim=N+g
        if mv<0.85: ng[g][rng.randrange(2)]=rng.randrange(lim)
        else:
            ng[g]=[rng.randrange(lim),rng.randrange(lim)]
        c=mk(ng,outs)
        # retarget outputs
        no=[]
        ok=True
        for o,t in zip(outs,T):
            if c.tt[o]==t: no.append(o); continue
            f=[x for x in range(N+len(ng)) if c.tt[x]==t]
            if not f: ok=False;break
            no.append(rng.choice(f))
        if not ok: continue
        c.outputs=no
        s2=score(c)
        d=(s2[0]-sc[0])+W*(s2[1]-sc[1])
        temp=0.3*(1-(time.time()-t0)/secs)+0.01
        if d<=0 or rng.random()<math.exp(-d/temp):
            gates,outs,sc,cur=ng,no,s2,c
            if sc<best[0]: best=(sc,[list(x) for x in gates],list(outs)); 
    return best,it
if __name__=='__main__':
    n,w,f,secs,seed,out=sys.argv[1:7]; n=int(n);w=int(w)
    d=json.load(open(f))
    if 'sorters' in d: raise SystemExit
    c=C(d['n'],d['w'],[[a,b] for a,b,*_ in d['gates']],d['outputs']).prune()
    best,it=run(c,float(secs),random.Random(int(seed)))
    (mx,M),gs,os=best
    cc=C(n,w,gs,os).prune()
    assert cc.sorts()
    print(n,w,f.split('/')[-1],'start',c.maxkill(),'->',cc.maxkill(),'M',cc.Mval(),'size',len(cc.gates),'iters',it)
    json.dump(cc.dump(),open(out,'w'))
