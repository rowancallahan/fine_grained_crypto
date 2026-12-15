"""T1: optimal-size circuits only. T3: inverter case, x:=0 vs x:=1 (prefix 0). T4: tight-3 at bit j => deaths at bit j+1 (same key)."""
import json,collections,sys
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import *
D='/home/user/fine_grained_crypto/sort_vs_check/data/nand3/'
def stats(c,cur,fix,i,N,full,G):
    out={}
    for v in (0,1):
        at0={0,full}|{var_tt(N,t) for t in range(N) if t not in fix}; at1=at0-{var_tt(N,i)}
        nxt=[cof(f,i,v,N) for f in cur]
        dead=len({cur[g] for g in G if cur[g] not in at0 and nxt[g] in at1})
        drop=len({cur[g] for g in G if cur[g] not in at0})-len({nxt[g] for g in G if nxt[g] not in at1})
        out[v]=(dead,drop,nxt)
    return out
T1=collections.Counter(); T3=collections.Counter(); T4=collections.Counter(); minsize={}
recs=[json.loads(l) for l in open(D+'pool.jsonl')]
recs=[d for d in recs if not d['mask'] and d['w']<=3]
for d in recs: minsize[d['w']]=min(minsize.get(d['w'],999),d['size'])
for d in recs:
    W=d['w']; c=Circ(W,d['gates'],d['outs'],0).clean(); N=c.N; full=ntt(N); F=c.tts(); G=range(N,len(F))
    opt=d['size']==minsize[W]
    for k in range(3):
        fix={}; cur=F[:]; prev=None
        for j in range(W):
            i=k*W+j; s=stats(c,cur,fix,i,N,full,G)
            d0,m0,nx=s[0]; d1,m1,_=s[1]
            mo=c.outs[j]; a,b=c.gates[mo-N]; inv=(a==b)
            if opt: T1[(W,min(d0,6),min(m0,6))]+=1
            if inv: T3[(W,min(d0,6),min(max(d0,d1),6),min(d0+d1,9))]+=1
            if prev is not None and prev==3: T4[(W,min(d0,6),min(m0,6))]+=1
            prev=d0; fix[i]=0; cur=nx
print('minimal sizes in pool (w:size):',minsize, '(exact optimum known only for w=1: 11)')
print('T1 optimal-size circuits (w, atom deaths, M drop): counts',sorted(T1.items()))
print('T3 inverter bits (w, deaths x:=0, max(d0,d1), d0+d1): low ones',[kv for kv in sorted(T3.items()) if kv[0][1]<=3][:12])
print('T4 bit after a tight-3 bit (w, deaths, M drop):',sorted(T4.items()))
