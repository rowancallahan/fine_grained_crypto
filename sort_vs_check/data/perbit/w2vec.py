import sys,json,collections
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from kill6_lib import ntt,var_tt
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import cof
C=collections.Counter(); ex={}
for l in open('/home/user/fine_grained_crypto/sort_vs_check/data/nand2/kill6_circuits.jsonl'):
    d=json.loads(l)
    if d['mask'] or d['w']!=2: continue
    w=2;N=4;full=ntt(N); v=[var_tt(N,i) for i in range(N)]
    for a,b in d['gates']: v.append(full&~(v[a]&v[b]))
    G=range(N,len(v))
    for k in range(2):
        fix=set();cur=v[:];vec=[]
        for j in range(w):
            i=k*w+j; at0={0,full}|{var_tt(N,t) for t in range(N) if t not in fix}; fix2=fix|{i}
            at1={0,full}|{var_tt(N,t) for t in range(N) if t not in fix2}; nxt=[cof(f,i,0,N) for f in cur]
            nf0=len({cur[g] for g in G if cur[g] not in at0}); nf1=len({nxt[g] for g in G if nxt[g] not in at1})
            dead=len({cur[g] for g in G if cur[g] not in at0 and nxt[g] in at1})
            vec.append((nf0-nf1,dead)); fix=fix2;cur=nxt
        key=tuple(vec); C[key]+=1; ex.setdefault(key,(d['size'],k,d['gates'],d['outs']))
for key,c in sorted(C.items())[:12]: print(key,c,ex[key][:2])
for key in sorted(C)[:3]: print(key,ex[key])
