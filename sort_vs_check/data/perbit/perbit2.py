"""Two keys, single-bit steps: zero key k bits MSB first (k8 zeroTop on the last key; both keys checked).
Per step j: NF drop, atom deaths, consumer merges. Plain (mask 0) NAND 2-key sorters from data/nand2."""
import sys,json,collections
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from kill6_lib import ntt,var_tt
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import cof
recs=[json.loads(l) for l in open('/home/user/fine_grained_crypto/sort_vs_check/data/nand2/kill6_circuits.jsonl')]
H=collections.defaultdict(collections.Counter); A=collections.defaultdict(collections.Counter); ex={}
for d in recs:
    if d['mask']: continue
    w=d['w']; N=2*w; full=ntt(N)
    v=[var_tt(N,i) for i in range(N)]
    for a,b in d['gates']: v.append(full&~(v[a]&v[b]))
    G=range(N,len(v))
    for k in range(2):
        fix=set(); cur=v[:]; drops=[]
        for j in range(w):
            i=k*w+j
            at0={0,full}|{var_tt(N,t) for t in range(N) if t not in fix}
            fix2=fix|{i}; at1={0,full}|{var_tt(N,t) for t in range(N) if t not in fix2}
            nxt=[cof(f,i,0,N) for f in cur]
            nf0=len({cur[g] for g in G if cur[g] not in at0}); nf1=len({nxt[g] for g in G if nxt[g] not in at1})
            dead=len({cur[g] for g in G if cur[g] not in at0 and nxt[g] in at1})
            drops.append((nf0-nf1,dead))
            H[(w,j)][nf0-nf1]+=1; A[(w,j)][dead]+=1
            key=(w,j,nf0-nf1); ex.setdefault(key,(d['size'],k))
            fix=fix2; cur=nxt
        resid=len({cur[g] for g in G if cur[g] not in {0,full}|{var_tt(N,t) for t in range(N) if t not in fix}})
        H[(w,'resid')][resid]+=1; H[(w,'sum')][sum(x[0] for x in drops)]+=1
        H[(w,'atomsum')][sum(x[1] for x in drops)]+=1
for key in sorted(H,key=str): print('NFdrop',key,sorted(H[key].items()))
for key in sorted(A,key=str): print('atomdeaths',key,sorted(A[key].items()))
