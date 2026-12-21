"""non-optimal SORT(2,3) circuits with r = 18, 19 gates (distinct classes, every gate used): replace a window of k gates
of an optimal circuit by k+e free slots, other gates keep their tables. usage: grow18.py e T [k]"""
import sys,random,time,pickle,glob; from tk import *
e,T=int(sys.argv[1]),float(sys.argv[2]); K=int(sys.argv[3]) if len(sys.argv)>3 else 3; rnd=random.Random(e*10+K)
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
base=list(fams.values()); n,o=lib.spec_sort(2,3); out={}; t0=time.time()
while time.time()-t0<T:
    g=rnd.choice(base); tts=lib.evalc(n,g)[n:]; r=len(g); k=K; i=rnd.randrange(0,r-k+1)
    fixed={}
    for jx,t in enumerate(tts[:i]): fixed[n+jx]=norm(t,n)
    for jx,t in enumerate(tts[i+k:]): fixed[n+i+k+e+jx]=norm(t,n)
    res,st=lib.synth(n,r+e,o,count=5,tlimit=15,distinct=True,used=True,fixed=fixed)
    for gg,ff,_ in res: out[ff]=gg
print('found',len(out)); pickle.dump(out,open('/tmp/claude-0/s/601994350410/scratchpad/s23plus%d_k%d.pkl'%(e,K),'wb'))
