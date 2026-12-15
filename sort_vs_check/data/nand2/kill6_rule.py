import sys, collections, json
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from kill6_analyze import *
rs=[r for r in load() if r['mask']==0 and r['w']>=2]
H=collections.Counter(); cat6=collections.Counter(); tot=0; ex={}
for r in rs:
    s=structure(r['c']); i=s['info']; g=i['g']
    T,Rd,Rr,C,D=s['T'],s['Rd'],s['Readers'],s['ConsT'],s['D']
    can=T|Rd|({g} if g is not None else set())
    assert can<=D
    n=len(can)
    H[(r['w'],n)]+=1
    if n==5:
        extra=(Rr|C)-can      # further guaranteed-dead: other readers of x/y, consumers of T
        kind=('4th reader' if (Rr-can) else '')+('+' if (Rr-can) and (C-can) else '')+('consumer of T' if (C-can) else '')
        cat6[(r['w'],kind or 'OTHER')]+=1
        ex.setdefault((r['w'],kind),r)
    tot+=1
print('canonical-5 = T ∪ {r,s,p,q} ∪ {g} size histogram (w,size):',sorted(H.items()))
print('when exactly 5, what else is guaranteed dead:',dict(cat6))
print('total',tot)
