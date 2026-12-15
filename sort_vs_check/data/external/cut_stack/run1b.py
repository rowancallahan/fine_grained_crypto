"""Information certificate: B-only wires feeding witness-set cut gates (cutB & wD) carry at most log2(#distinct value vectors) bits of the log2 R_k needed;
the rest must go through wires feeding non-witness gates. g_cert = ceil(log2(R/dv)) (wires, hence >= that many non-witness mixed gates)."""
import json, math
from cutlib import *
from pool import pool
import numpy as np
def wirevals(a,wires,k):
    """distinct value vectors of given wires over assignments of the others' variables (wires are B-only so any k-values give same)"""
    N=a.N; rows=1<<N
    if not wires: return 1
    cols=[np.unpackbits(np.frombuffer(a.tt[u].to_bytes(rows//8,'little'),dtype=np.uint8),bitorder='little') for u in wires]
    m=np.array(cols).T
    return len({r.tobytes() for r in m})
if __name__=="__main__":
    res={}
    for n,w in ((3,2),(3,3),(4,2),(4,3)):
        for nm,c in pool(n,w):
            a=A(c); N=a.N; rr=[]
            for k in range(n):
                cut,cutB=a.cut(k); wm,wd,rd=a.witness(k); R=a.Rk(k)
                Uw=set(); Uo=set()
                for x in cutB:
                    u,v=c.gates[x-N]
                    for p,q in ((u,v),(v,u)):
                        if p!=q and a.keys[p] and k not in a.keys[p] and k in a.keys[q]:
                            (Uw if x in rd|wd else Uo).add(p)
                Uw_only=Uw-Uo   # wires that feed only witness gates
                dv=wirevals(a,sorted(Uw_only),k)
                g=max(0,math.ceil(math.log2(R/dv)-1e-9))
                rr.append(dict(key=k,R=R,Uwit=len(Uw_only),dv=dv,g_cert=g,Uother=len(Uo)))
            res[f'{n}_{w}/{nm}']=rr
    json.dump(res,open('out_part1b.json','w'))
    for cell in ('3_2','3_3','4_2','4_3'):
        L=[r for k,v in res.items() if k.startswith(cell+'/') for r in v]
        print(cell,len(L),'min g_cert',min(r['g_cert'] for r in L),'#g_cert==0:',sum(r['g_cert']==0 for r in L),'min Uother',min(r['Uother'] for r in L),'median Uwit',sorted(r['Uwit'] for r in L)[len(L)//2],'log2R',round(math.log2(L[0]['R']),2))
