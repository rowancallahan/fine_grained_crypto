"""collect all stored families, close under the two top ties, store (data, resid)."""
import glob, os
from collections import Counter
from common import *
data={}
def add(w,f,o):
    if (w,f) not in data: data[(w,f)]=o
s31=load('sort31')
for r,L in s31.items():
    for f in L: add(1,f,'sort31_%d'%r)
c=load('composed')
for w,L in c.items():
    for f in L: add(w,f,'composed')
for fn in glob.glob(PK+'small_*.pkl'):
    for w,f,o in pickle.load(open(fn,'rb')): add(w,f,o)
for (w,f) in data: assert has_sort(f,w),(w,o)
resid={}; todo=[k for k in data if k[0]>=2]
while todo:
    w,f=todo.pop(); rs=top_ties(f,w); resid[(w,f)]=rs
    for rf in rs:
        assert has_sort(rf,w-1)
        if (w-1,rf) not in data:
            data[(w-1,rf)]='res'
            if w-1>=2: todo.append((w-1,rf))
print(sorted(Counter((w,o.split('_')[0]) for (w,f),o in data.items()).items()))
for w in (2,3):
    ks=[k for k in data if k[0]==w]
    if ks: print('w',w,'plain best top kill histogram',sorted(Counter(max(len(k[1])-len(r) for r in resid[k]) for k in ks).items()))
print('w=1 min size',min(len(f) for (w,f) in data if w==1))
save('closed',(data,resid))
