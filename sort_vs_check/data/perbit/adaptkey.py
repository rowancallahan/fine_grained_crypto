"""3-key pool, plain sorters, key := 0 bit by bit. Per circuit: best key's (min over j atom deaths) and (sum atom deaths)."""
import sys,json,collections
from perbit import *
for W in (1,2,3):
    Hmin=collections.Counter(); Hsum=collections.Counter()
    for l in open(D+'pool.jsonl'):
        d=json.loads(l)
        if d['w']!=W or d['mask']: continue
        rs=[row for k,v,row in run(Circ(W,d['gates'],d['outs'],0)) if v==0]
        Hmin[max(min(r[1] for r in row) for row in rs)]+=1
        Hsum[max(sum(r[1] for r in row) for row in rs)-(5*W-1)]+=1
    print('w',W,'best key: min_j atom deaths',sorted(Hmin.items()),'| best key: sum atom deaths - (5w-1)',sorted(Hsum.items())[:4])
