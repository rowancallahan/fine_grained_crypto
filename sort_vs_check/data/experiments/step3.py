import sys, itertools
from synth import synth
def rows(codes):
    eq,lt,gt=codes; R=[]
    for st in codes:
        for a in (0,1):
            for b in (0,1):
                if st==eq: mn,mx=a&b,a|b; nx = eq if a==b else (lt if a<b else gt)
                elif st==lt: mn,mx,nx=a,b,lt
                else: mn,mx,nx=b,a,gt
                R.append((st+(a,b),(mn,mx)+nx))
    return R
for name,codes in [('onehot',((1,0,0),(0,1,0),(0,0,1))),('e,l,g=(0,0,0),(0,0,1),(1,1,0)',((0,0,0),(0,0,1),(1,1,0))),('(0,0,0),(1,0,0),(0,1,1)',((0,0,0),(1,0,0),(0,1,1)))]:
    for k in (6,7):
        r=synth(5,rows(codes),k,tlim=40); print(name,k,r,flush=True)
        if r not in (None,'unk'): break
