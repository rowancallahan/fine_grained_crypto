import sys,json,collections
from perbit import *
W=int(sys.argv[1])
recs=[json.loads(l) for l in open(D+'pool.jsonl') if json.loads(l)['w']==W]
mn={}; ex={}
for d in recs:
    c=Circ(d['w'],d['gates'],d['outs'],d['mask'])
    for k,v,row in run(c):
        for j,r in enumerate(row):
            key=(d['mask']!=0,v,j)
            if r[1]<mn.get(key,99): mn[key]=r[1]; ex[key]=(d['src'],d['size'],k,r)
for key in sorted(mn): print('w',W,'masked',key[0],'v',key[1],'j',key[2],'min atom deaths',mn[key],ex[key])
