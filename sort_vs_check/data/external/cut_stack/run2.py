"""Part 2b: prefix-only cut. P_j = non-atom, non-const gates whose semantic support is within bit positions < j (all keys), j=1..w-1."""
import json, math, numpy as np
from cutlib import *
from pool import pool
FUB={3:13,4:75}
def Rj(a,j):
    """# distinct restricted lower-bit output functions (outputs with bit>=j) over all prefix assignments (top j bits of every key)."""
    n,w,N=a.n,a.w,a.N; rows=1<<N
    pre=[p for p in range(N) if p%w<j]; low=[p for p in range(N) if p%w>=j]
    outs=[o for t,o in enumerate(a.c.outputs) if t%w>=j]
    arr=np.array([np.unpackbits(np.frombuffer(a.tt[o].to_bytes(rows//8,'little'),dtype=np.uint8),bitorder='little') for o in outs])
    idx=np.arange(rows)
    pk=np.zeros(rows,dtype=np.int64); lk=np.zeros(rows,dtype=np.int64)
    for t,p in enumerate(pre): pk|=((idx>>p)&1)<<t
    for t,p in enumerate(low): lk|=((idx>>p)&1)<<t
    M=np.zeros((1<<len(pre),1<<len(low),len(outs)),dtype=np.uint8); M[pk,lk,:]=arr.T
    return len({M[i].tobytes() for i in range(M.shape[0])})
def alldeaths(a):
    D=set(); per=[]; DM=set()
    for k in range(a.n):
        r=a.deaths(k); per.append(r[2]); D|=r[2]; DM|=r[3]
    return D,per,DM
res={}
for n,w in ((3,2),(3,3),(4,2),(4,3)):
    for nm,c in pool(n,w):
        a=A(c); N=a.N; D,per,DM=alldeaths(a); wall=set()
        for k in range(n): wall|=a.witness(k)[1]
        rows=[]
        for j in range(1,w):
            pv={p for p in range(N) if p%w<j}
            inP=lambda x: x<N or (a.sup[x]<=pv)
            P=[x for x in a.G if a.sup[x] and inP(x) and a.tt[x] not in a.atoms and a.tt[x]!=a.M]
            Pset=set(P)
            Pfun=len({a.tt[x] for x in P}); Pfun_c=len({min(a.tt[x],a.M&~a.tt[x]) for x in P})
            X=[x for x in P if any((y==-1) or (y not in Pset and not inP(y)) for y in a.cons.get(x,[]))]
            # atom-valued wires & input wires of prefix vars crossing
            atomw=[x for x in list(range(N))+list(a.G) if a.tt[x] in a.atoms and a.sup[x]<=pv and a.sup[x]
                   and any((y==-1) or not inP(y) for y in a.cons.get(x,[]))]
            inp_cross=[x for x in range(N) if x%w<j and any((y==-1) or not inP(y) for y in a.cons.get(x,[]))]
            Xs=set(X)
            rows.append(dict(j=j,P=len(P),Pfun=Pfun,Pfun_c=Pfun_c,X=len(X),Xfun=len({a.tt[x] for x in X}),atom_cross=len(atomw),input_cross=len(inp_cross),
                 X_not_in_anydeath=len(Xs-D),X_not_in_anydeathM=len(Xs-DM),X_not_in_wall=len(Xs-wall),X_minus_deaths_per_key=[len(Xs-d) for d in per],
                 R_j=Rj(a,j),fub=FUB[n],log2R=math.log2(Rj(a,j))))
        res[f'{n}_{w}/{nm}']=rows
json.dump(res,open('out_part2b.json','w'))
for cell in ('3_2','3_3','4_2','4_3'):
    L=[r for k,v in res.items() if k.startswith(cell+'/') for r in v]
    for j in sorted({r['j'] for r in L}):
        Lj=[r for r in L if r['j']==j]
        f=lambda key:(min(r[key] for r in Lj),sorted(r[key] for r in Lj)[len(Lj)//2],max(r[key] for r in Lj))
        print(cell,'j',j,'#circ',len(Lj),'Pfun',f('Pfun'),'X',f('X'),'Xfun',f('Xfun'),'atomx',f('atom_cross'),'inpx',f('input_cross'),'X\\anydeath',f('X_not_in_anydeath'),'X\\anydeathM',f('X_not_in_anydeathM'),'X\\wall',f('X_not_in_wall'),'R_j',f('R_j'),'fub',Lj[0]['fub'],'#X<log2R',sum(r['X']<r['log2R'] for r in Lj),'#X==0',sum(r['X']==0 for r in Lj),'#perkey X\\d==0',sum(m==0 for r in Lj for m in r['X_minus_deaths_per_key']))
