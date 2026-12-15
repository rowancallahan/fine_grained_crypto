"""v=0 unmasked: atom deaths A, and consumer merges M = consumers NAND(r,h) of a gate r that dies to const 1,
non-atom before and after, whose image equals the image of some other member with a different pre-function."""
import sys,json,collections
from perbit import *
W=int(sys.argv[1]); H=collections.Counter(); ex={}
for l in open(D+'pool.jsonl'):
    d=json.loads(l)
    if d['w']!=W or d['mask']: continue
    c=Circ(d['w'],d['gates'],d['outs'],0).clean(); N=c.N; w=W; full=ntt(N); F=c.tts(); G=range(N,len(F))
    for k in range(3):
        fix={}; cur=F[:]
        for j in range(w):
            i=k*w+j; fix2=dict(fix); fix2[i]=0
            at0={0,full}|{var_tt(N,t) for t in range(N) if t not in fix}; at1={0,full}|{var_tt(N,t) for t in range(N) if t not in fix2}
            nxt=[cof(f,i,0,N) for f in cur]
            A={cur[g] for g in G if cur[g] not in at0 and nxt[g] in at1}
            one={g for g in G if cur[g] not in at0 and nxt[g]==full}
            pre=collections.defaultdict(set)
            for g in G:
                if cur[g] not in at0 and nxt[g] not in at1: pre[nxt[g]].add(cur[g])
            M=set()
            for g in G:
                a,b=c.gates[g-N]
                if (a in one or b in one) and cur[g] not in at0 and nxt[g] not in at1 and len(pre[nxt[g]])>1: M.add(cur[g])
            key=(j,len(A),min(len(M),3)); H[key]+=1; ex.setdefault(key,(d['src'],k))
            fix=fix2; cur=nxt
for key in sorted(H): print('w',W,'j,A,min(M,3)',key,H[key],ex[key])
