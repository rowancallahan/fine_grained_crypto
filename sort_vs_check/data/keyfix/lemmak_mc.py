import json, collections
from phi import *
from lemmak_deg import anf, deg
print("cell: rank_aff(F) [= #nonlinear-gate lower bound], rank_aff(F'), diff, maxdeg(F)-1, w, 4w-2")
for (n,w) in [(3,2),(3,3),(4,2)]+[(m,1) for m in range(3,9)]:
    V=n*w; FULL=(1<<(1<<V))-1; vt=var_tables(V); NV=[v^FULL for v in vt]
    F=sorter_tables(n,w); aff=[FULL]+vt
    ra=rank(aff); rF=rank(aff+F)-ra
    Fp=residual_sorter(n,w,0,0,V)  # residual on cube key0:=0 (full-cube tables valid on cube; take as functions on cube)
    M=cube_mask(V,{j:0 for j in range(w)})
    affc=[M]+[v&M for v in vt[w:]]; rc=rank(affc)
    rFp=rank(affc+[f&M for f in Fp])-rc
    rFc=rank(affc+[f&M for f in F])-rc   # F restricted to cube, mod aff
    dm=max(deg(f,V,NV) for f in F)
    print((n,w),'rankaffF',rF,'rankaff_resid',rFp,'diff',rF-rFp,'sch',dm-1,'4w-2',4*w-2)
