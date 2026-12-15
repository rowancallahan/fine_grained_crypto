import sys, json, time
from cutlib import *
from pool import pool
from math import comb, log2
def Uinfo(a,k):
    N=a.N; U=set()
    for g,(x,y) in enumerate(a.c.gates):
        for u,v in ((x,y),(y,x)):
            if u!=v and a.keys[u] and k not in a.keys[u] and k in a.keys[v]: U.add(u)
    na=[u for u in U if u>=N and a.tt[u] not in a.atoms]
    return dict(U=len(U),U_nonatom=len(na),U_nonatom_funcs=len({a.tt[u] for u in na}))
def stats(c):
    a=A(c); n,w=a.n,a.w; mc=a.mincone(); rows=[]
    for k in range(n):
        single,pre,dm,dmm=a.deaths(k); wm,wd,rd=a.witness(k); cut,cutB=a.cut(k); Rk=a.Rk(k)
        a2={x for x in mc if len(a.keys[x])>=2}
        rows.append(dict(key=k,cut=len(cut),cutB=len(cutB),deaths=len(dm),deathsMerge=len(dmm),dsingle=len(single),dprefix=len(pre),
            cut_minus_deaths=len(cut-dm),cut_minus_deathsMerge=len(cut-dmm),cut_minus_w3=len(cut-wm),cut_minus_wD=len(cut-wd),cut_minus_readers=len(cut-rd),
            cut_minus_deaths_and_w=len(cut-dm-wd),
            cutB_minus_deaths=len(cutB-dm),cutB_minus_wD=len(cutB-wd),cutB_minus_w3=len(cutB-wm),cutB_minus_readers=len(cutB-rd),cutB_minus_deathsMerge=len(cutB-dmm),**Uinfo(a,k),w3=len(wm),wD=len(wd),readers=len(rd),Rk=Rk,half_log2R=log2(Rk)/2,
            a2=len(a2),a2_minus_deaths=len(a2-dm),a2_minus_deathsMerge=len(a2-dmm),a2_minus_wD=len(a2-wd)))
    return rows
if __name__=='__main__':
    res={}
    for n,w in ((3,2),(3,3),(4,2),(4,3)):
        t=time.time()
        for nm,c in pool(n,w):
            res[f'{n}_{w}/{nm}']=dict(gates=len(c.gates),keys=stats(c))
        print(n,w,'%.0fs'%(time.time()-t),flush=True)
    json.dump(res,open('out_part1.json','w'))
