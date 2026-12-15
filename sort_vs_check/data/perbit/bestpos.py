"""Exact (truth tables), 3-key plain pool: best key per circuit; per-position min atom deaths and M drop; total vs 5w-1."""
import json,collections,sys
from perbit import *
for W in map(int,sys.argv[1:]):
    pd=collections.defaultdict(list); pm=collections.defaultdict(list); tot=[]; mins=[]
    for l in open(D+'pool.jsonl'):
        d=json.loads(l)
        if d['w']!=W or d['mask']: continue
        rs=[row for k,v,row in run(Circ(W,d['gates'],d['outs'],0)) if v==0]
        row=max(rs,key=lambda row:(min(r[1] for r in row),sum(r[0] for r in row)))
        for j,r in enumerate(row): pd[j].append(r[1]); pm[j].append(r[0])
        tot.append((sum(r[1] for r in row),sum(r[0] for r in row),d['size'],d['src']))
    print('w',W,'circuits',len(tot),'per-pos min atom deaths',[min(pd[j]) for j in range(W)],
          'per-pos min M drop',[min(pm[j]) for j in range(W)],'min total deaths',min(tot)[0],'min total M drop',min(t[1] for t in tot),'5w-1',5*W-1,
          'smallest circuit',min(t[2] for t in tot))
