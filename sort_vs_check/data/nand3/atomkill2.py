import sys, json, collections
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from classify import *
recs=[json.loads(l) for l in open(D+'pool.jsonl')]
for w in (2,3,4):
    cs=[Circ(d['w'],d['gates'],d['outs'],d['mask']) for d in recs if d['w']==w and d['mask']==0]
    L=[{i*w:0 for i in range(3)},{i*w:1 for i in range(3)}]
    K=[{i*w+j:vv for j in range(w)} for i in range(3) for vv in (0,1)]
    def at(c,fix):
        dead,tags,*_=classify(c,fix); return sum(1 for k in dead if 'merge' not in tags[k])
    ml=10**9; mk=10**9; mlw=None
    for c in cs:
        a=[at(c,f) for f in L]; b=[at(c,f) for f in K]
        ml=min(ml,max(a)); mk=min(mk,max(b))
    print('w',w,'min over circuits of max(atom000,atom111)=',ml,' min over circuits of best atom key-removal =',mk)
