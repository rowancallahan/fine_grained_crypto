"""Upper bound on min N of a sorter residual: evaluate a known 3-key sorter circuit on the residual's
rows, take the cone of the outputs, count distinct nontrivial classes (mod complement, no literals).
usage: restrict_count.py CIRCUIT.json FIX   (FIX as in resid_sat.py: key.bit=val,...)"""
import sys, json
d=json.load(open(sys.argv[1])); n,W=d['n'],d['w']; N=n*W
fix={tuple(map(int,k.split('.'))):int(v) for k,v in (x.split('=') for x in sys.argv[2].split(',') if x)}
free=[(i,j) for i in range(n) for j in range(W) if (i,j) not in fix]; NI=len(free)
R=1<<NI; cols=[]
for p in range(N):
    i,j=divmod(p,W); col=[]
    for r in range(R):
        bit={**fix}
        for t,f in enumerate(free): bit[f]=(r>>(NI-1-t))&1
        col.append(bit[(i,j)])
    cols.append(col)
for a,b,f in d['gates']: cols.append([f[2*cols[a][r]+cols[b][r]] for r in range(R)])
outs=d.get('outputs') or list(range(len(cols)-N, len(cols)))
# cone
need=set(); stack=list(outs)
while stack:
    x=stack.pop()
    if x<N or x in need: continue
    need.add(x); a,b,_=d['gates'][x-N]; stack+=[a,b]
def norm(c): return tuple(c) if c[0]==0 else tuple(1-v for v in c)
lits={norm(cols[p]) for p in range(N)}
cls={norm(cols[x]) for x in need}
cls={c for c in cls if len(set(c))>1 and c not in lits}
print(sys.argv[1].split('/')[-1],'fix',sys.argv[2],'inputs',NI,'cone gates',len(need),'classes',len(cls))
