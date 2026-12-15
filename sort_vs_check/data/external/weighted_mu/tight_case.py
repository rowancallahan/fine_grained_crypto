"""Inspect the instances that attain the death-only minimum 1+2*alpha: what are the dying members?"""
import json,os
from wmu import *
HERE=os.path.dirname(os.path.abspath(__file__))
pool=json.load(open(os.path.join(HERE,'pool.json'))); rows=json.load(open(os.path.join(HERE,'sorter_drop.json')))
for r in rows:
    if abs(r['dth0']-1)<1e-9:
        n,w=map(int,r['cell'].split('_')); N=n*w
        nm,gates,outs=[x for x in pool[r['cell']] if x[0]==r['circ']][0]
        F=Fam(N,gates,outs); k,j=r['key'],r['j']; R0=[(k*w+t,0) for t in range(j)]; R1=R0+[(k*w+j,0)]; S0=F.members(R0)
        x=k*w+j; xv=F.restr(F.V[x],R0)
        D=[f for f in S0 if (lambda g:g==0 or g==F.M or g in F.pos)(F.restr(f,R1))]
        desc=[]
        for f in D:
            g=F.restr(f,R1); kind='->0' if g==0 else '->1' if g==F.M else '->lit'
            tag='neg(x)' if f==F.M&~xv else ('has_complement_in_S' if (F.M&~f) in S0 else 'class-single')
            desc.append((kind,tag))
        print(r['cell'],r['circ'],'key',k,'bit',j,'dying',len(D),desc)
