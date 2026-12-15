"""Does some key have a non-inverter min-output gate at every bit? (3-key plain pool, key := 0)"""
import json,collections
from perbit import *
for W in (1,2,3):
    H=collections.Counter()
    for l in open(D+'pool.jsonl'):
        d=json.loads(l)
        if d['w']!=W or d['mask']: continue
        c=Circ(W,d['gates'],d['outs'],0)
        ok=[]
        for k,v,row in run(c):
            if v: continue
            # row[j][3] = gates of dying outputs; the min output gate is the one going to 0: take any with a!=b check on all
            ok.append(all(all(a!=b for (a,b) in r[3]) for r in row))
        H[(sum(ok))]+=1
    print('w',W,'#keys with all-bits non-inverter output gates: hist',sorted(H.items()))
