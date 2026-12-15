import sys, json, collections
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from classify import *
recs=[json.loads(l) for l in open(D+'pool.jsonl')]
for w in (2,3,4):
    cs=[Circ(d['w'],d['gates'],d['outs'],d['mask']) for d in recs if d['w']==w and d['mask']==0]
    pats={'layer000':{i*w:0 for i in range(3)},'layer111':{i*w:1 for i in range(3)}}
    for i in range(3):
        for vv in (0,1): pats[f'key{i}={vv}']={i*w+j:vv for j in range(w)}
    print('w',w,len(cs))
    best={}
    for name,fix in pats.items():
        mn=10**9; mnt=10**9; mntop=10**9;mnsplit=None
        for c in cs:
            dead,tags,*_=classify(c,fix)
            at=sum(1 for k in dead if 'merge' not in tags[k])
            mn=min(mn,at); mnt=min(mnt,len(dead))
            cnt=collections.Counter(primary(tags[k]) for k in dead)
            sp=cnt.get('out',0)+cnt.get('topfn',0)
            mntop=min(mntop,sp)
        print(' ',name,'min atom-dead (no merges)',mn,' min total',mnt,' min (out+topfn)',mntop)
