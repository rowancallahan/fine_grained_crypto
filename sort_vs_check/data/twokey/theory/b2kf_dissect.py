import sys; sys.path.insert(0,'.')
from b2kf_lib import *
R='../../'
for name,C in [('sort_3_3',load(R+'machine/circuits/sort_3_3.json')),('N50',load(R+'twokey/newupper/circ_3_3_N50_s4.json')),('net-cmp17',None)]:
    if C is None: C=net_circuit(3,3,NETS[3])
    n,w=C['n'],C['w'];N=n*w
    for k,c in [(0,0),(0,1),(2,0)]:
        kl,dead=kill(C,k,c,True); L=live(C)
        keyw=set(range(k*w,k*w+w)); direct=[g for g in L if C['gates'][g][0] in keyw or C['gates'][g][1] in keyw]
        outs=set(C['outputs']); od=[g for g in dead if N+g in outs]
        # residual survivors: gates of S not dead
        print(name,'key',k,'c',c,'kill',kl,'size',len(L),'residual',len(L)-kl,'dead directly fed by key bits',len([g for g in dead if g in direct]),'of',len(direct),'dead that are outputs',len(od),'(fixed key outs',w,')')
