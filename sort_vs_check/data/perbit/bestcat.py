"""Best key, inverter-shaped bits: which death categories appear (D1 out, D23 input of out, D23r input+reader, D4 reader, oth)."""
import json,collections
from perbit import *
for W in (1,2,3):
    H=collections.Counter(); n=0
    for l in open(D+'pool.jsonl'):
        d=json.loads(l)
        if d['w']!=W or d['mask']: continue
        rs=[(k,row) for k,v,row in run(Circ(W,d['gates'],d['outs'],0)) if v==0]
        k,row=max(rs,key=lambda kr: min(r[1] for r in kr[1]))
        for r in row:
            if any(a==b for a,b in r[3]):
                n+=1; H[tuple(sorted(r[2].items()))]+=1
    print('w',W,'inverter bits at best key',n)
    for c,m in H.most_common(6): print('   ',c,m)
