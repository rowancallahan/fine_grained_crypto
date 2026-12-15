import sys, collections
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import an4p
def pairs(r,f):
    c=r['circ']; N=c.N; nimg=r['nimg']
    return {frozenset((nimg[a],nimg[b])) if a!=b else frozenset((nimg[a],)) for x in r['cl'][f] for a,b in [c.gates[x-N]]}
def rootkind(r,f):
    c=r['circ']; N=c.N; M=c.M; nimg=r['nimg']; ks=set()
    for x in r['cl'][f]:
        a,b=c.gates[x-N]; va,vb=nimg[a],nimg[b]
        if a==b: ks.add('inv')
        elif M in (va,vb): ks.add('c1')
        elif 0 in (va,vb): ks.add('c0')
        else: ks.add('plain')
    return ks
def main(n,w):
    rs=an4p.run(n,w); tot=collections.Counter(); mins=[]
    for r in rs:
        roots=0; prop=0; rk=collections.Counter()
        for g,fs in r['groups'].items():
            if len(fs)<2: continue
            P=[pairs(r,f) for f in fs]
            common=set.intersection(*[set(p) for p in P])
            if common: prop+=len(fs)-1
            else:
                roots+=len(fs)-1
                # root type: kinds present
                ks=tuple(sorted(set().union(*[rootkind(r,f) for f in fs])))
                rk[ks]+=1
        mins.append((roots,prop,len(r['dead'])))
        for k,v in rk.items(): tot[k]+=v
    print(n,w,len(rs),'min roots',min(m[0] for m in mins),'min prop',min(m[1] for m in mins),'inst with 0 roots',sum(1 for m in mins if m[0]==0))
    print('   root group kind sets',dict(tot))
    print('   min deaths',min(m[2] for m in mins),'  min (roots+deaths)',min(m[0]+m[2] for m in mins))
for a in [(4,1),(4,2),(4,3),(5,2),(5,3)]: main(*a)
