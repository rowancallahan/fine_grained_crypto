"""w=1, 3 inputs: for each plain NAND sorter, atom deaths / NF drop when fixing input x:=0, for each x; min over circuits of max over x."""
import sys,json,collections
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import *
H=collections.Counter(); HD=collections.Counter(); ex={}
for l in open('/home/user/fine_grained_crypto/sort_vs_check/data/nand3/pool.jsonl'):
    d=json.loads(l)
    if d['w']!=1 or d['mask']: continue
    c=Circ(1,d['gates'],d['outs'],0).clean(); N=3; full=ntt(N); F=c.tts(); G=range(N,len(F))
    at0={0,full}|{var_tt(N,t) for t in range(N)}
    best=(0,0)
    for x in range(N):
        at1=at0-{var_tt(N,x)}; nxt=[cof(f,x,0,N) for f in F]
        dead=len({F[g] for g in G if F[g] not in at0 and nxt[g] in at1})
        drop=len({F[g] for g in G if F[g] not in at0})-len({nxt[g] for g in G if nxt[g] not in at1})
        best=max(best,(dead,drop))
    H[best[0]]+=1; HD[best]+=1; ex.setdefault(best[0],(d['src'],c.size()))
print('max over x of atom deaths: hist',sorted(H.items()),ex)
print(sorted(HD.items())[:6])
