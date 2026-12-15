import json
from circ import simplify, verify
import programs as P, tricks as T, sidebases as SB
NS=[2,3,4,5,8]; WS=[1,2,3,4,8]
def checkers(n,w):
    d={'ripple': P.checker_ripple(n,w), 'maj': P.checker_maj(n,w)}
    if w==2: d['checkertwo']=P.checker_k2(n)
    return d
def sorters(n,w):
    net=P.net_batcher(n); d={}
    for name,f in [('tie',P.cmpx_tie),('shared',P.cmpx_shared),('mux',P.cmpx_mux),('andmin',P.cmpx_andmin)]:
        d['batcher+'+name]=P.sorter_with(n,w,net,f)
    if w==2: d['batcher+box22']=P.sorter_net(n,2,net,'box')
    if w==1: d['count']=P.sorter_1bit_best(n)
    if 2<=w<=3: d['bucket']=T.build_bucket(n,w)[0]
    return d
rows=[]
for w in WS:
    for n in NS:
        rec={'n':n,'w':w}
        for kind,cands in (('check',checkers(n,w)),('sort',sorters(n,w))):
            bestB=bestN=bestA=None
            for name,c in cands.items():
                s=simplify(c) if n*w<=16 else c
                verify(s,kind,n,w)
                nd=SB.to_nand(s); verify(nd,kind,n,w)
                a=SB.and_count(s)
                if bestB is None or s.size<bestB[0]: bestB=(s.size,name)
                if bestN is None or nd.size<bestN[0]: bestN=(nd.size,name)
                if bestA is None or a<bestA[0]: bestA=(a,name)
            rec[kind]={'b2':bestB,'nand':bestN,'and':bestA}
        rows.append(rec); print(json.dumps(rec),flush=True)
json.dump(rows,open('side_matrix.json','w'),indent=0)
