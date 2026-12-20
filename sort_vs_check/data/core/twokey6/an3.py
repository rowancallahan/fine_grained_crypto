import sys,pickle,glob; from tk import *
from collections import Counter
fams={}
for fn in glob.glob('/tmp/claude-0/s/601994350410/scratchpad/sort23_*.pkl'): fams.update(pickle.load(open(fn,'rb')))
print('SORT(2,3) families',len(fams),Counter(len(f) for f in fams))
H=Counter(); B=Counter(); S=Counter(); P=Counter()
for f in fams:
    t,b,s=kills(f,3); H[max(t)]+=1; B[max(b)]+=1; S[max(x+y for x,y in s)]+=1; P[max(s)]+=1
print('best top-tie kill',sorted(H.items())); print('best bottom-tie kill',sorted(B.items()))
print('best two-step (a0:=c then b0:=c) total',sorted(S.items())); print('best (l1,l2) pairs',sorted(P.items()))
