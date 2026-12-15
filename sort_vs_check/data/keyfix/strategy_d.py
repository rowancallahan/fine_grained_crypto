"""strategy (d): averaging over extreme key fixings. Tests: loss >= |T_k u D|, sum_k |T_k|, per-key private readers.
usage: python3 strategy_d.py fam.json ..."""
import sys, json
from verify_sl import *
def run(fn):
    c=json.load(open(fn)); n,w=c['n'],c['w']; R=checks(c); V=R['V']; S,FULL=R['S'],R['FULL']
    wires=R['wires']; gates=c['gates']
    cl=lambda t: canon(t,S,FULL)
    triv={0}|{cl(x) for x in R['var']}
    # classes -> list of gates
    cls={}
    for t,(op,a,b) in enumerate(gates):
        k=cl(wires[V+t])
        if k in triv: continue
        cls.setdefault(k,[]).append((a,b))
    out=set(cl(x) for x in R['want'])-triv
    rows=[];Tsets=[]
    for k in range(n):
        keyv=set(range(k*w,(k+1)*w))
        T={q for q,gl in cls.items() if all(a in keyv or b in keyv for a,b in gl)}
        Tsets.append(T)
    for k in range(n):
        T=Tsets[k]; keyv=set(range(k*w,(k+1)*w))
        priv=T-set().union(*[Tsets[j] for j in range(n) if j!=k])
        for val in (0,(1<<w)-1):
            fixed={k*w+j:(val>>(w-1-j))&1 for j in range(w)}
            g,f,S2,F2=restricted(c,fixed,R['var'],wires,V)
            # which classes die: restricted classes of surviving
            tr={0}|{canon(x,S2,F2) for x in f}
            cons=set()  # classes whose all gates become trivial
            imgs={}
            for t,(op,a,b) in enumerate(gates):
                q=cl(wires[V+t])
                if q in triv: continue
                imgs.setdefault(q,set()).add(canon(g[t],S2,F2))
            D={q for q,s in imgs.items() if s<= tr}
            Dout=D&out
            loss=R['N']-len({x for s in imgs.values() for x in s}-tr)
            rows.append((k,val,loss,len(T),len(T|D),len(Dout),len(D),len(priv)))
    return n,w,R['N'],rows
for fn in sys.argv[1:]:
    n,w,N,rows=run(fn)
    print(fn,'keys',n,'w',w,'N',N,'2w',2*w)
    for r in rows: print('  k%d:=%d loss=%d |T|=%d |T u D|=%d |D&out|=%d |D|=%d priv=%d'%r)
    ls=[r[2] for r in rows]; print('  sum loss',sum(ls),'avg/w',sum(ls)/len(ls)/w,'min/w',min(ls)/w,'max/w',max(ls)/w,' sumT',sum(r[3] for r in rows[::2]),' loss>=T|D ok:',all(r[2]>=r[4] for r in rows))
