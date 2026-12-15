"""Analyze w=1 NAND sorters from jsonl (n, gates, outs): per (x, value) atom deaths and NF drop."""
import sys,json,collections
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from kill6_lib import ntt,var_tt
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import cof
B0=collections.Counter(); B01=collections.Counter(); W0=collections.Counter(); ex={}
for l in open(sys.argv[1]):
    d=json.loads(l); n=d['n']; N=n; full=ntt(N)
    f=[var_tt(N,i) for i in range(N)]
    for a,b in d['gates']: f.append(full&~(f[a]&f[b]))
    # keep only distinct, needed gates
    need=set(); st=[o for o in d['outs'] if o>=N]
    while st:
        k=st.pop()
        if k in need: continue
        need.add(k); st+= [p for p in d['gates'][k-N] if p>=N]
    G=sorted(need); at0={0,full}|{var_tt(N,t) for t in range(N)}
    r={}
    for x in range(N):
        for val in (0,1):
            at1=at0-{var_tt(N,x)}; nx=[cof(h,x,val,N) for h in f]
            dead=len({f[g] for g in G if f[g] not in at0 and nx[g] in at1})
            drop=len({f[g] for g in G if f[g] not in at0})-len({nx[g] for g in G if nx[g] not in at1})
            r[x,val]=(dead,drop)
    b0=max(r[x,0] for x in range(N)); b01=max(r.values()); w0=min(r[x,0] for x in range(N))
    B0[b0]+=1; B01[b01]+=1; W0[w0]+=1; ex.setdefault(b0,(d['G'],d['gates'],d['outs']))
print('best x, value 0 (deaths,drop):',sorted(B0.items()))
print('best x, value 0/1:',sorted(B01.items()))
print('worst x, value 0:',sorted(W0.items()))
print('example of min best0:',ex[min(ex)])
