"""Pool check of the candidate: inverter-shaped min output, inverter input t not reading x => NF drop >= 5?"""
import json,collections,sys
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import *
D='/home/user/fine_grained_crypto/sort_vs_check/data/nand3/'
for W in (1,2,3):
    H=collections.Counter(); ex={}
    for l in open(D+'pool.jsonl'):
        d=json.loads(l)
        if d['w']!=W or d['mask']: continue
        c=Circ(W,d['gates'],d['outs'],0).clean(); N=c.N; full=ntt(N); F=c.tts(); G=range(N,len(F))
        for k in range(3):
            fix={}; cur=F[:]
            for j in range(W):
                i=k*W+j; fix2=dict(fix); fix2[i]=0
                at0={0,full}|{var_tt(N,t) for t in range(N) if t not in fix}; at1=at0-{var_tt(N,i)}
                nxt=[cof(f,i,0,N) for f in cur]
                mo=c.outs[j]  # min key bit j (key 0 output slot)
                a,b=c.gates[mo-N]
                if a==b and a>=N:
                    t=a; reads=i in c.gates[t-N]
                    dead=len({cur[g] for g in G if cur[g] not in at0})-len({nxt[g] for g in G if nxt[g] not in at1})
                    key=(reads,min(dead,6)); H[key]+=1; ex.setdefault(key,(d['src'],k,j))
                fix=fix2; cur=nxt
    print('w',W,'(t reads x, NF drop):',sorted(H.items()))
    print('   ex',{k:v for k,v in ex.items() if k[1]<5})
