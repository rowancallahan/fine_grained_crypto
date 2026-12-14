import sys, glob, subprocess, json
sys.path.insert(0,'..')
import tk, kf
bad=0
for p in sorted(glob.glob('start_*.txt')):
    L=open(p).read().split('\n'); w,s=map(int,L[0].split())
    if w==5 and False: continue
    gates=[]
    for l in L[1:1+s]:
        o,a,b=map(int,l.split()); gates.append(((o>>3&1,o>>2&1,o>>1&1,o&1),a,b))
    c={'n':2,'w':w,'gates':gates,'outputs':None}
    cols=kf.evaluate(c); items=tk.menu(w)
    ks=[tk.kills(c,cols,it['rho']) for it in items]; N0=tk.N_of(cols,2*w)
    out=subprocess.run(['./mk','eval',str(w),p],capture_output=True,text=True).stdout
    kc=[int(x.split('=')[-1]) for x in out.split('\n')[1].split()[1:]]
    ok = kc==ks
    print(p, 'N0',N0,'max',max(ks),'min',min(ks),'cnt',sum(k==max(ks) for k in ks),'C++ match',ok, out.split('\n')[0])
    bad+= not ok
print('MISMATCH',bad)
