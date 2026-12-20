"""SORT(3,1) families: all 6- and 7-gate irredundant (exhausted), 8-gate sample. SORT(2,2) 9-gate circuits (pool)."""
import sys; sys.path.insert(0,'../crazy')
import lib
from common import *
out={}
for r,cap,tl in ((6,10**6,600),(7,10**6,600),(8,3000,300)):
    res,st=lib.synth(3,r,sort_outs(1),count=cap,tlimit=tl)
    out[r]=[f for _,f,_ in res]; print('SORT(3,1)',r,len(res),st,flush=True)
save('sort31',out)
# SORT(2,2): inputs level*2+key ; lib.spec_sort(2,2)
n,o=lib.spec_sort(2,2)
res,st=lib.synth(n,9,o,count=400,tlimit=600)
print('SORT(2,2) 9',len(res),st,flush=True)
save('sort22',[(g,oi) for g,_,oi in res])
