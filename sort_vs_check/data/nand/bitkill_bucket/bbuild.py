"""Build NAND bucket (counting) sorters: B2 bucket (tricks.build_bucket, thermometer variants) -> NAND via sidebases.to_nand
(lazy polarity), plus the two-key lead's B2 (5,3) bucket json mapped the same way. Returns bklib.C circuits."""
import sys, os, json, subprocess
HERE=os.path.dirname(os.path.abspath(__file__)); ND=os.path.dirname(HERE)
sys.path.insert(0,os.path.join(HERE,'mm')); sys.path.insert(0,os.path.join(ND,'bitkill')); sys.path.insert(0,ND); sys.path.insert(0,os.path.join(ND,'keykill'))
import programs as P, tricks as T, sidebases as SB
from circ import Circ
from kklib import C
class Lazy:
    """pruned NAND gate list; .build() makes the (memory-heavy) bklib circuit with truth tables"""
    def __init__(s,n,w,gates,outs):
        N=n*w; st=list(outs); seen=set()
        while st:
            x=st.pop()
            if x<N or x in seen: continue
            seen.add(x); st+=gates[x-N][:2]
        L=sorted(seen); m={i:i for i in range(N)}
        for k,x in enumerate(L): m[x]=N+k
        s.n,s.w,s.N=n,w,N
        s.gates=[[m[gates[x-N][0]],m[gates[x-N][1]]] for x in L]; s.outputs=[m[o] for o in outs]
    def build(s): return C(s.n,s.w,s.gates,s.outputs)
def to_C(n,w,nc):
    return Lazy(n,w,[[a,b] for a,b,_ in nc.gates],nc.outputs)
def bucket(n,w,variant):
    old=P.thermo_best
    f=(lambda c,xs: P.THERMO[variant](c,xs)) if variant!='best' else old
    T.P.thermo_best=f
    try: c,_=T.build_bucket(n,w)
    finally: T.P.thermo_best=old
    return c
def circuits(n,w):
    out=[]
    for v in ('best','net','fa','pair'):
        try: c=bucket(n,w,v)
        except Exception as e: print('skip',v,e); continue
        out.append((f'bk_{v}',c,to_C(n,w,SB.to_nand(c))))
    return out
def b2json(n,w):
    p=os.path.join(HERE,f'b2pb_bucket_{n}_{w}.json')
    if not os.path.exists(p): return []
    d=json.load(open(p)); c=Circ(n*w,d['gates'],d['outputs'])
    return [(f'b2json_{n}_{w}',c,to_C(n,w,SB.to_nand(c)))]
