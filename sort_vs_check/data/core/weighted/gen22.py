import sys; sys.path.insert(0,'../crazy')
import lib, time
from common import *
n,o=lib.spec_sort(2,2); pool=[]
for r in (9,10):
    res,st=lib.synth(n,r,o,count=40,tlimit=60,verbose=False)
    pool+=[(g,oi) for g,_,oi in res]; print('SORT(2,2)',r,len(res),st,flush=True)
    save('sort22',pool)
