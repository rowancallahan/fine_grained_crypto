import sys; sys.path.insert(0,'../weighted')
from tk import *
from compose import json2lib
for w in map(int,sys.argv[1:]):
    g,oi=json2lib('../../machine/circuits/sort_2_%d.json'%w); f=fam_of(g,2*w)
    t,b,s=kills(f,w); print('SORT(2,%d) json size'%w,len(g),'classes',len(f),'top-tie kills',t,'bottom-tie',b,'two-step',s,flush=True)
