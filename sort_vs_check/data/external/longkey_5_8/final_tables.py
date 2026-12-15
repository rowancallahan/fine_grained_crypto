import sys, random; sys.path.insert(0,'.')
import outcount
from lk import *
import build as build_mod
w=8; random.seed(11)
print("sanity: clamp formula == sorted merge for spreads:")
for n in (3,5,8): 
    a=sorted(random.sample(range(1,256),n-1)); print(n, sorted_check(a,n,w))
print("m | max over 40 random spreads of construction NF (clamp1) | LB outputs (same a) | 3mw-w-1")
for m in (2,3,4,5,8,16):
    best=(0,0,None)
    for rep in range(40):
        a=sorted(random.sample(range(1,256),m-1)); c=build_mod.clamp1(a,m,w)
        if c>best[0]: best=(c,outcount.fastclasses(a,m,w),a)
    print(m, best[0], best[1], 3*m*w-w-1, "ratio", round(best[0]/(m*w),2))
