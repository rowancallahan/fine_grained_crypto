import json, random, sys, itertools
from build import *
CMPS['mux']=cmp_mux
random.seed(1)
def load_given(n):
    out=[]
    c=json.load(open(D+'machine/circuits/sort_%d_2.json'%n)); c=c.get('circuit',c) if isinstance(c,dict) else c
    out.append(('given_sort_n_2',c))
    if n==3:
        for l in open(D+'search/constructed.jsonl'):
            d=json.loads(l)['circuit']
            if d['kind']=='sort' and d['n']==3 and d['w']==2: out.append(('constructed3',d))
    if n==2:
        # Lean sort22
        T={'or':[0,1,1,1],'xor':[0,1,1,0],'andn':[0,0,1,0]}
        G=[(0,2,'or'),(1,3,'xor'),(0,4,'xor'),(1,6,'andn'),(2,6,'andn'),(0,8,'xor'),(3,9,'andn'),(7,10,'or'),(5,11,'xor')]
        # gate refs: .gate k -> 4+k ; inputs as index
        spec=[('or',('i',0),('i',2)),('xor',('i',1),('i',3)),('xor',('i',0),('g',0)),('andn',('i',1),('g',2)),
              ('andn',('i',2),('g',2)),('xor',('i',0),('g',4)),('andn',('i',3),('g',5)),('or',('g',3),('g',6)),('xor',('g',1),('g',7))]
        r=lambda t:t[1] if t[0]=='i' else 4+t[1]
        gates=[[r(a),r(b),T[f]] for f,a,b in spec]
        out.append(('lean_sort22',dict(kind='sort',n=2,w=2,size=9,gates=gates,outputs=[8,12,4,11])))
    return out
def variants(n):
    res=[]
    for nm,net in nets(n).items():
        for cn in list(CMPS):
            res.append(('net-%s-%s'%(nm,cn),keynet(n,net,cn)))
        for t in range(2):
            mix=[random.choice(list(CMPS)) for _ in net]
            res.append(('net-%s-mix%d'%(nm,t),keynet(n,net,mix)))
    nn=nets(n)
    for m in itertools.product(['net','add'],repeat=3):
        for netn in ['batcher','insertion']:
            if 'net' not in m and netn=='insertion': continue
            for lf in (0,1):
                c=histogram(n,m,[nn[netn]]*3,lf)
                res.append(('hist-%s-%s-l%d'%('+'.join(m),netn,lf),c))
    return res
def main(ns):
    rows=[]
    for n in ns:
        cands=load_given(n)+variants(n)
        for name,c in cands:
            o=circ_ok(c)
            if o is None:
                print('FAIL',n,name); continue
            a=analyze(c); s=summarize(a); s.update(n=n,name=name,size=len(c['gates']),order=o)
            rows.append(s); 
    json.dump(rows,open('results_%s.json'%('_'.join(map(str,ns))),'w'))
    return rows
if __name__=='__main__':
    main([int(x) for x in sys.argv[1:]])
