"""Idea 3 (literature): n=3, substitute key c := key a bit by bit (MSB first). Per-bit M drop and atom deaths.
Endpoint family contains a 2-key sorter (min(a,b), max(a,b)) and literal middle outputs. Best ordered pair (c,a) per circuit."""
import json,collections,sys
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import *
D='/home/user/fine_grained_crypto/sort_vs_check/data/nand3/'
def subst(f,c,a,N):
    Va=var_tt(N,a); full=ntt(N)
    return (Va & cof(f,c,1,N)) | (full & ~Va & cof(f,c,0,N))
for W in (1,2,3):
    pos=collections.defaultdict(list); tot=[]
    for l in open(D+'pool.jsonl'):
        d=json.loads(l)
        if d['w']!=W or d['mask']: continue
        c=Circ(W,d['gates'],d['outs'],0).clean(); N=c.N; full=ntt(N); F=c.tts(); G=range(N,len(F))
        best=None
        for kc in range(3):
            for ka in range(3):
                if kc==ka: continue
                cur=F[:]; gone=set(); row=[]
                for j in range(W):
                    xc=kc*W+j; xa=ka*W+j
                    atoms0={0,full}|{var_tt(N,t) for t in range(N) if t not in gone}
                    nxt=[subst(f,xc,xa,N) for f in cur]
                    atoms1=atoms0-{var_tt(N,xc)}
                    m0=len({cur[g] for g in G if cur[g] not in atoms0}); m1=len({nxt[g] for g in G if nxt[g] not in atoms1})
                    dead=len({cur[g] for g in G if cur[g] not in atoms0 and nxt[g] in atoms1})
                    row.append((m0-m1,dead)); gone.add(xc); cur=nxt
                key=(sum(r[0] for r in row),min(r[0] for r in row))
                if best is None or key>best[0]: best=(key,row)
        for j,r in enumerate(best[1]): pos[j].append(r)
        tot.append((best[0][0],d['size']))
    print('w',W,'circuits',len(tot),'best pair: per-pos min M drop',[min(r[0] for r in pos[j]) for j in range(W)],
          'per-pos min atom deaths',[min(r[1] for r in pos[j]) for j in range(W)],'min total M drop',min(t[0] for t in tot),'needed 5w-1 =',5*W-1)
