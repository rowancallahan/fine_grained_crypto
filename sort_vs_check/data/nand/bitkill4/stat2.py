import sys; sys.path.insert(0,'/tmp/claude-0/s/778134310358/scratchpad')
from an4 import *
n,w=int(sys.argv[1]),int(sys.argv[2])
rs=run(n,w)
cnt=collections.Counter()
for r in rs:
    c=r['circ']; N=c.N; img=r['img']; k,j=r['k'],r['j']; xt=k*w+j
    Rset=set(r['R'])
    rdr=set(img[g+N] for g,(a,b) in enumerate(c.gates) if (g+N) in c.live() and xt in (a,b) and img[g+N] in r['cl'])
    rdrR=len(rdr&Rset)
    g0=c.gates[c.outputs[j]-N]
    inv = (img[g0[0]]==img[g0[1]])
    # case A inputs are nonatoms distinct
    a_na = [img[y] in r['cl'] for y in g0]
    cnt[(len(Rset)>=3, len(rdr), rdrR, inv, tuple(a_na))]+=1
for k,v in sorted(cnt.items()): print(k,v)
