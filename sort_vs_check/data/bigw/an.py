"""Sampled analysis (NOT exhaustive): functions represented by values on P structured random points.
Per key k, bits zeroed MSB-first (key := 0): per-bit atom deaths and M drop, best key."""
import sys,random,collections
from gen import *
w=int(sys.argv[1]); P=int(sys.argv[2]) if len(sys.argv)>2 else 4096; random.seed(w)
N=3*w; MASK=(1<<P)-1
def point():
    # keys with random shared prefixes so ties at every depth occur
    base=[random.getrandbits(1) for _ in range(w)]; z=[]
    for i in range(3):
        p=random.randint(0,w)
        z+= base[:p]+[random.getrandbits(1) for _ in range(w-p)]
    if random.random()<0.3:  # zero/one keys
        i=random.randrange(3); v=random.getrandbits(1); z[i*w:(i+1)*w]=[v]*w
    return z
pts=[point() for _ in range(P)]
col=[sum(pts[r][i]<<r for r in range(P)) for i in range(N)]
def evalc(c,inp):
    v=list(inp)
    for a,b in c.g: v.append(MASK&~(v[a]&v[b]))
    return v
def verify(c,outs):
    v=evalc(c,col)
    for r in range(0,P,7):
        ks=[sum(pts[r][i*w+j]<<(w-1-j) for j in range(w)) for i in range(3)]; s=sorted(ks)
        got=[sum(((v[outs[i*w+j]]>>r)&1)<<(w-1-j) for j in range(w)) for i in range(3)]
        if got!=s: return False
    return True
res=collections.defaultdict(list); tot=[]; drops=collections.defaultdict(list)
circs=all_circuits(w)
for name,c,outs in circs:
    assert verify(c,outs),name
    # needed gates only
    need=set(); st=[o for o in outs if o>=N]
    while st:
        k=st.pop()
        if k in need: continue
        need.add(k); st+=[p for p in c.g[k-N] if p>=N]
    G=sorted(need); best=None
    for k in range(3):
        fixed=set(); row=[]
        cur=evalc(c,col)
        for j in range(w):
            x=k*w+j
            inp=[0 if (i in fixed or i==x) else col[i] for i in range(N)]
            nxt=evalc(c,inp)
            at0={0,MASK}|{col[i] for i in range(N) if i not in fixed}
            at1=at0-{col[x]}
            dead=len({cur[g] for g in G if cur[g] not in at0 and nxt[g] in at1})
            drop=len({cur[g] for g in G if cur[g] not in at0})-len({nxt[g] for g in G if nxt[g] not in at1})
            row.append((dead,drop)); fixed.add(x); cur=nxt
        key=(min(r[0] for r in row),sum(r[1] for r in row))
        if best is None or key>best[0]: best=(key,k,row)
    (mn,tdrop),k,row=best
    for j,(dd,dp) in enumerate(row): res[j].append(dd); drops[j].append(dp)
    tot.append((name,len(G),mn,tdrop,sum(r[0] for r in row),[r[0] for r in row]))
print('w',w,'P',P,'circuits',len(circs),'(sampled; exhaustive infeasible at 3w inputs)')
print(' per position: min best-key atom deaths', [min(res[j]) for j in range(w)])
print(' per position: min best-key M drop     ', [min(drops[j]) for j in range(w)])
print(' min total best-key atom deaths',min(t[4] for t in tot),' min total M drop',min(t[3] for t in tot),' target 5w-1 =',5*w-1)
print(' sizes',sorted(set(t[1] for t in tot))[:5],'...')
t=min(tot,key=lambda t:t[2]); print(' worst circuit',t[0],'size',t[1],'per-bit deaths',t[5])
