import sys,json
from perbit import *
src,W,K,J=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
d=[json.loads(l) for l in open(D+'pool.jsonl') if json.loads(l)['src']==src and json.loads(l)['w']==W][0]
c=Circ(d['w'],d['gates'],d['outs'],d['mask']).clean(); N=c.N; w=c.w; full=ntt(N)
names=[f'{"abc"[t//w]}{t%w}' for t in range(N)]+[f'g{g}' for g in range(N,N+c.size())]
for g,(a,b) in enumerate(c.gates): print(names[N+g],'= NAND(',names[a],names[b],')', 'OUT' if N+g in c.outs else '')
F=c.tts(); fix={K*w+t:0 for t in range(J)}
cur=[restrict_fix(f,fix,N) for f in F]; i=K*w+J; nxt=[cof(f,i,0,N) for f in cur]
fix2=dict(fix); fix2[i]=0
at0={0,full}|{var_tt(N,t) for t in range(N) if t not in fix}; at1={0,full}|{var_tt(N,t) for t in range(N) if t not in fix2}
G=range(N,len(F))
def nm(f,at):
    for t in range(N):
        if f==var_tt(N,t): return names[t]
    return {0:'0',full:'1'}.get(f,None)
print('deaths:',[names[g]+'->'+nm(nxt[g],at1) for g in G if cur[g] not in at0 and nxt[g] in at1])
img={}
for g in G:
    if cur[g] in at0: continue
    if nxt[g] in at1: continue
    img.setdefault(nxt[g],set()).add(cur[g])
reps={}
for g in G:
    if cur[g] not in at0 and nxt[g] not in at1: reps.setdefault(nxt[g],[]).append(names[g])
print('merge groups:',[v for v in reps.values() if len({cur[int(x[1:])] for x in v})>1])
