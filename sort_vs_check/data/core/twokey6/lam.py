"""Potential Psi = N + lam * sum_j X_j. Step condition at pair j: count_j + lam*(X_j - dX_others) >= 6,
count_j = |readers ∪ succ(constant)| at the best c (no merge gates). Find which lam works for all families
(a) with j = top fixed, (b) with the best j per family."""
import pickle,glob; from tk import *
from an import restrict_fam
from fractions import Fraction as Fr
from collections import Counter
exec(open('masked.py').read().split('fams={}')[0])   # reuse stats/resolve
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
rows=[]
for f,g in fams.items():
    tts=lib.evalc(n,g); st=stats(g,n,3); per={}
    for j in range(3):
        xa,xb=2*j,2*j+1; best=None
        for c in (0,1):
            fix={xa:c,xb:c}; raw,_=restrict_fam(tts,n,fix); img=[norm(x,4) for x in raw]
            rd={k for k,(a,b,_) in enumerate(g) if a in fix or b in fix}
            C={k for k in range(len(g)) if img[n+k]==0}
            succ={k for k,(a,b,_) in enumerate(g) if (a-n) in C or (b-n) in C}
            cnt=len(rd|succ)
            if best is None or cnt>best: best=cnt
        per[j]=(best,st[j][0])
    rows.append(per)
# dX_others measured in masked.py; here use the conservative dX_others = max observed increase (+3) only for j=1 -> pair 2
def ok(lam, rule):
    for per in rows:
        if rule=='top': js=[0]
        else: js=[0,1,2]
        if not any(per[j][0] + lam*(per[j][1] - (3 if j==1 else 0)) >= 6 for j in js): return False
    return True
for lam in [Fr(0),Fr(1,4),Fr(1,3),Fr(1,2),Fr(1),Fr(2)]:
    print('lam',lam,'top-only:',ok(lam,'top'),' best pair (worst-case dX):',ok(lam,'any'))
print('top pair: (count, X_top): ',sorted(Counter((p[0][0],p[0][1]) for p in rows).items()))
