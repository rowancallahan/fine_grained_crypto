import sys, random; sys.path.insert(0,'.')
from lk import *; from thresh import suffix_cost
random.seed(4)
for w,k in [(4,3),(4,4),(5,3)]:
    for rep in range(4):
        A=tuple(sorted(random.sample(range(1,1<<w),k)))
        T=prep_targets(thresholds(A,w),w,'b2')
        print(w,k,A,'outs',len(T),'SAT N',minsize(T,w,'b2',hi=40,cap=120),'suffix-chain',suffix_cost(A,w),flush=True)
