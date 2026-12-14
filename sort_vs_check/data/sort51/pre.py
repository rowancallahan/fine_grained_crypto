"""SAT with fixed prefix of known gates. usage: pre.py n prefix total_size [solver]; prefix in {sort22, sort3, fa3, sort22x, sort33}"""
import sys,json,time
from sat2 import synth
from verify import check
n=int(sys.argv[1]); pre=sys.argv[2]; tot=int(sys.argv[3]); solver=sys.argv[4] if len(sys.argv)>4 else 'cadical195'
R=1<<n
x=lambda i:[(r>>i)&1 for r in range(R)]
cols=[x(i) for i in range(n)]
pg=[]  # prefix gates [a,b,tt] tt index 2*a+b
def add(a,b,tt):
    pg.append([a,b,tt]); c=[tt[2*u+v] for u,v in zip(cols[a],cols[b])]; cols.append(c); return len(cols)-1
OR=[0,1,1,1];AND=[0,0,0,1];XOR=[0,1,1,0]
def sorter(a,b): return add(a,b,OR),add(a,b,AND)
if pre=='sort22': sorter(0,1); sorter(2,3)
elif pre=='sort3':
    o,a=sorter(0,1); o2,a2=sorter(a,2) ; o3,a3=sorter(o,o2)  # sort3 via 3 comparators
elif pre=='fa3':
    t=add(0,1,XOR); add(t,2,XOR); u=add(0,1,AND); v=add(t,2,AND); add(u,v,OR)
elif pre=='sort22x': sorter(0,1); sorter(2,3); 
elif pre=='ha2': add(0,1,XOR); add(0,1,AND)
elif pre=='ha22': add(0,1,XOR); add(0,1,AND); add(2,3,XOR); add(2,3,AND)
elif pre=='none': pass
s=tot-len(pg)
tg=[[int(bin(r).count('1')>=k) for r in range(R)] for k in range(1,n+1)]
c,dt=synth(cols,tg,s,solver)
res={'n':n,'prefix':pre,'total':tot,'result':'SAT' if c else 'UNSAT','time':round(dt,1)}
if c:
    N=n+len(pg); gates=pg+c['gates']
    circ={'kind':'sort','n':n,'w':1,'size':len(gates),'gates':gates,'outputs':[c['outputs'][n-1-i] for i in range(n)]}
    assert check(circ); res['circuit']=circ
print(json.dumps(res),flush=True)
