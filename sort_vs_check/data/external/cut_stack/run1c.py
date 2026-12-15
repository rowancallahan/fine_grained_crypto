"""Same as run1b but witnesses W_all = union over ALL keys' witness sets (D1-D3 + readers), since the 3nw count restricts bits of every key."""
import json, math
from cutlib import *
from pool import pool
from run1b import wirevals
res={}
for n,w in ((3,2),(3,3),(4,2),(4,3)):
    for nm,c in pool(n,w):
        a=A(c); N=a.N; Wall=set(); Wm=set(); cuts=[]
        for k in range(n):
            wm,wd,rd=a.witness(k); Wall|=wd; Wm|=wm; cuts.append(a.cut(k)[1])
        rr=[]
        for k in range(n):
            cutB=cuts[k]; R=a.Rk(k); Uw=set(); Uo=set()
            for x in cutB:
                u,v=c.gates[x-N]
                for p,q in ((u,v),(v,u)):
                    if p!=q and a.keys[p] and k not in a.keys[p] and k in a.keys[q]:
                        (Uw if x in Wall else Uo).add(p)
            only=Uw-Uo; dv=wirevals(a,sorted(only),k)
            rr.append(dict(key=k,cutB=len(cutB),cutB_minus_Wall=len(cutB-Wall),cutB_minus_Wmin=len(cutB-Wm),Uwit=len(only),dv=dv,R=R,Uother=len(Uo),
                           g_cert=max(0,math.ceil(math.log2(R/dv)-1e-9))))
        union=set().union(*cuts)
        res[f'{n}_{w}/{nm}']=dict(keys=rr,union_cutB=len(union),union_minus_Wall=len(union-Wall),Wall=len(Wall),gates=len(c.gates))
json.dump(res,open('out_part1c.json','w'))
for cell in ('3_2','3_3','4_2','4_3'):
    V=[v for k,v in res.items() if k.startswith(cell+'/')]; L=[r for v in V for r in v['keys']]
    print(cell,len(V),'cutB\\Wall min/med',min(r['cutB_minus_Wall'] for r in L),sorted(r['cutB_minus_Wall'] for r in L)[len(L)//2],
      '| min g_cert',min(r['g_cert'] for r in L),'#0:',sum(r['g_cert']==0 for r in L),'| union cutB\\Wall min',min(v['union_minus_Wall'] for v in V),'| min Wall',min(v['Wall'] for v in V),'gates min',min(v['gates'] for v in V))
