"""SORT(3,2) synthesis with the first 6 gates fixed to an optimal SORT(3,1) circuit on the top bits. usage: topfirst.py r T"""
import sys; sys.path.insert(0,'../crazy')
import lib
from common import *
r,T=int(sys.argv[1]),float(sys.argv[2])
g31,_,_=lib.synth(3,6,sort_outs(1),count=1,tlimit=60)[0][0]
tts=lib.evalc(6,g31)[6:]          # same gate list on 6 vars: inputs 0,1,2 are the top bits
res,st=lib.synth(6,r,sort_outs(2),count=1,tlimit=T,fixed={6+i:norm(t,6) for i,t in enumerate(tts)})
print('r',r,'found',len(res),st,flush=True)
for gates,f,oi in res:
    fam=family(lib.evalc(6,gates)[6:],6); assert has_sort(fam,2)
    print('classes',len(fam),'top-tie kills',[len(fam)-len(x) for x in top_ties(fam,2)],gates,flush=True)
    save('small_topfirst_%d'%r,[(2,fam,'topfirst%d'%r)])
