"""pattern table: under the best top tie, how many merges are 'absorbing gates' (restriction equals the
restriction of one of the gate's own inputs, up to complement)?"""
import pickle,glob; from tk import *
from an import restrict_fam
from collections import Counter
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
n=6; R=1<<n; iv4=set(lib.invars(4))
def support(t): return [i for i in range(n) if any(((t>>r)&1)!=((t>>(r|1<<i))&1) for r in range(R) if not (r>>i)&1)]
def swap01(t): return sum(1<<r for r in range(R) if (t>>((r&~3)|((r&1)<<1)|((r>>1)&1)))&1)
T=Counter(); EX=Counter(); KC=Counter()
for f,g in fams.items():
    tts=lib.evalc(n,g)
    first=next(t for t in tts[n:] if swap01(t)!=t)
    best=None
    for c in (0,1):
        img,_=restrict_fam(tts,n,{0:c,1:c}); img=[norm(x,4) for x in img]
        trivimg=lambda x: x==0 or x in iv4
        topo=set(); triv=set(); absorb=set(); absorbI=set()
        for k,(a,b,op) in enumerate(g):
            node=n+k; cl=norm(tts[node],n)
            if set(support(tts[node]))<={0,1}: topo.add(cl); continue
            if trivimg(img[node]): triv.add(cl); continue
            for inp in (a,b):
                if img[inp]==img[node] and norm(tts[inp],n)!=cl:
                    absorb.add(cl)
                    if not (set(support(tts[inp]))&{0,1}): absorbI.add(cl)
        kill=len(f)-len(residual_family(f,n,{0:c,1:c})[0])
        merges=kill-len(topo)-len(triv)
        r=(kill,len(topo),len(triv),merges,len(absorb),len(absorbI))
        if best is None or r[0]>best[0]: best=r
    T[best]+=1
    K=len({norm(t,n) for t in tts[n:] if set(support(t))<={0,1}}|{norm(first,n)})
    KC[(K,best[3],best[4])]+=1
print('(kill, top-only, become-trivial, merges, absorbing gates, absorbing with top-independent input): count')
for k,v in sorted(T.items()): print(' ',k,v)
print('(|K|, merges, absorbing): count')
for k,v in sorted(KC.items()): print(' ',k,v)
