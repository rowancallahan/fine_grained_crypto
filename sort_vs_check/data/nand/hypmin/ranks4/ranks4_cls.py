import sys
import sys, os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from hypmin import *
def classify(n,tabs):
    P=1<<(n+1); A=atoms(n); Q=1<<n
    nm={}
    ys={'y%d'%t:''.join(str((q>>(t-1))&1) for q in range(Q)) for t in range(1,n+1)}
    ys['0']='0'*Q; ys['1']='1'*Q
    inv={v:k for k,v in ys.items()}
    rows=[]
    for i,t in enumerate(tabs):
        h0=''.join(str(t[2*q]) for q in range(Q)); h1=''.join(str(t[2*q+1]) for q in range(Q))
        rows.append((i,h0,h1))
    dead=[i for i,h0,h1 in rows if h0 in inv]
    groups={}
    for i,h0,h1 in rows:
        if h0 not in inv: groups.setdefault(h0,[]).append(i)
    merges={k:v for k,v in groups.items() if len(v)>1}
    return rows,dead,merges,inv
if __name__=='__main__':
    n=int(sys.argv[1]); tabs=[[int(c) for c in s] for s in sys.argv[2:]]
    rows,dead,merges,inv=classify(n,tabs)
    names={}
    for i,h0,h1 in rows: print(i,h0,h1,'DEAD->'+inv[h0] if i in dead else '', 'free' if h0==h1 else '')
    print('deaths',dead,'merges',merges)
