"""Idea 1: per-key potential. T_j = 1 if bit j is 'troubled' (min_j gate is an inverter ¬t; variant A: any inverter; B: t reads x_{k,j}).
mu = M + alpha*T(next bit). Delta mu_j = dM_j + alpha*(T_j - T_{j+1}), T_w = 0. Check min_j Delta mu_j and start cost alpha*T_0."""
import json,collections,sys
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import *
D='/home/user/fine_grained_crypto/sort_vs_check/data/nand3/'
seqs=collections.defaultdict(list)
for l in open(D+'pool.jsonl'):
    d=json.loads(l)
    if d['mask'] or d['w']>3: continue
    W=d['w']; c=Circ(W,d['gates'],d['outs'],0).clean(); N=c.N; full=ntt(N); F=c.tts(); G=range(N,len(F))
    for k in range(3):
        fix=set(); cur=F[:]; seq=[]
        for j in range(W):
            i=k*W+j; at0={0,full}|{var_tt(N,t) for t in range(N) if t not in fix}; at1=at0-{var_tt(N,i)}
            nxt=[cof(f,i,0,N) for f in cur]
            dM=len({cur[g] for g in G if cur[g] not in at0})-len({nxt[g] for g in G if nxt[g] not in at1})
            dead=len({cur[g] for g in G if cur[g] not in at0 and nxt[g] in at1})
            a,b=c.gates[c.outs[j]-N]; inv=a==b
            tA=int(inv); tB=int(inv and i in c.gates[a-N])
            seq.append((dM,dead,tA,tB)); fix.add(i); cur=nxt
        seqs[W].append(seq)
for W,S in sorted(seqs.items()):
    for var,ti in (('A any inverter',2),('B inverter+t reads x',3)):
        for use,idx in (('M drop',0),('atom deaths',1)):
            out=[]
            for alpha in (0,1,2,3):
                worst=99
                for seq in S:
                    T=[s[ti] for s in seq]+[0]
                    for j,s in enumerate(seq): worst=min(worst,s[idx]+alpha*(T[j]-T[j+1]))
                out.append((alpha,worst))
            print('w',W,var,'|',use,'| (alpha, min per-step Delta mu):',out)
