import sys,ast
from killeval import *
n=int(sys.argv[1]); gates=ast.literal_eval(sys.argv[2])
t=tables(n,gates); R=1<<n
S=classes(n,t[n:])
ok=[nrm(sum(1<<a for a in range(R) if bin(a).count('1')>=k),R) in {nrm(f,R) for f in t[n:]} for k in range(1,n+1)]
N,k=kills(n,gates); print('thresholds present',ok,'N',N,'maxkill',max(k.values()),sorted(k.items()))
# which gates die
Rr=R
def dies(v,c):
    seen={};out=[]
    for i,f in enumerate(t[n:]):
        cl=nrm(f,R)
        if cl in S:
            g=nrm(restrict(n,f,v,c),R)
            triv = g==0 or g in {nrm(sum(1<<a for a in range(R) if a>>j&1),R) for j in range(n)}
            if triv: out.append((n+i,'triv'))
            elif g in seen: out.append((n+i,'=%d'%seen[g]))
            else: seen[g]=n+i
    return out
for v in range(n):
    for c in (0,1): print((v,c),dies(v,c))
