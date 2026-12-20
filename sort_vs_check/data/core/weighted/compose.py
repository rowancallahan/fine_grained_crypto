"""composed three-key sorters from 3 two-key sorter circuits (CE networks), w=2 (SAT pool) and w=3 (json)."""
import sys, random, json; sys.path.insert(0,'../crazy')
from common import *
rnd=random.Random(0)
def run2(gates,oi,xs,ys,F):
    """evaluate a lib-format 2-key sorter (inputs l*2+key) on wire tts; return (min bits, max bits), all gate tts"""
    v=[]; w=len(xs)
    for l in range(w): v+= [xs[l],ys[l]]
    allg=[]
    for a,b,op in gates:
        x,y=v[a],v[b]; t=0
        if op[0]: t|=x&~y
        if op[1]: t|=~x&y
        if op[2]: t|=x&y
        v.append(t&F); allg.append(t&F)
    return [v[oi[l*2]] for l in range(w)],[v[oi[l*2+1]] for l in range(w)],allg
NETS=[[(0,1),(1,2),(0,1)],[(1,2),(0,1),(1,2)],[(0,2),(0,1),(1,2)],[(0,2),(1,2),(0,1)],[(0,1),(0,2),(1,2)],[(1,2),(0,2),(0,1)]]
def compose(w,pool,net):
    m=nv(w); F=full(m); iv=invars(m)
    keys=[[iv[l*3+k] for l in range(w)] for k in range(3)]; alltt=[]
    for i,j in net:
        g,oi=rnd.choice(pool); lo,hi,ag=run2(g,oi,keys[i],keys[j],F); keys[i],keys[j]=lo,hi; alltt+=ag
    fam=family(alltt,m); assert has_sort(fam,w); return fam
def json2lib(fn):
    d=json.load(open(fn)); n,w=d['n'],d['w']; perm=[(i%w)*2+i//w for i in range(2*w)]
    # convert to lib format through truth tables: re-express each gate as (a,b,op) with complement folding
    gates=[];neg={}
    for a,b,tt in d['gates']:
        A=perm[a] if a<2*w else a; B=perm[b] if b<2*w else b
        na,nb=neg.get(A,0),neg.get(B,0)
        t=[tt[2*(va^na)+(vb^nb)] for va in (0,1) for vb in (0,1)]
        c=t[0]; t=[x^c for x in t]
        g=len(gates)+2*w; neg[g]=c
        gates.append((A,B,(t[2],t[1],t[3])))
    oi=[]
    for l in range(w):
        for k in range(2): o=d['outputs'][k*w+l]; assert neg.get(o,0)==0; oi.append(o)
    return gates,oi
if __name__=='__main__':
    out={2:set(),3:set()}
    p22=[tuple(x) for x in load('sort22')]+[json2lib('../../machine/circuits/sort_2_2.json')]
    for _ in range(3000): out[2].add(compose(2,p22,rnd.choice(NETS)))
    p23=[json2lib('../../machine/circuits/sort_2_3.json')]
    for net in NETS: out[3].add(compose(3,p23,net))
    print({w:len(s) for w,s in out.items()})
    save('composed',out)
