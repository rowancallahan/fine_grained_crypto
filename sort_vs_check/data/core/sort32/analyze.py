"""verify a SORT(3,2) json circuit on all 64 inputs and report class count, top/bottom tie kills,
and whole-key comparisons present (and whether they feed outputs of both levels). usage: analyze.py file.json..."""
import sys, itertools
sys.path.insert(0,'../weighted')
from common import family, restrict, nv, norm
from wres import load_json, evalc, check, M, ROWS
def cmp_tts():
    res={}
    for i,j in itertools.permutations(range(3),2):
        for nm,op in (('<',lambda x,y:x<y),('<=',lambda x,y:x<=y)):
            t=0
            for r in range(ROWS):
                k=[sum(((r>>(L*3+q))&1)<<(1-L) for L in range(2)) for q in range(3)]
                if op(k[i],k[j]): t|=1<<r
            res[norm(t,6)]='k%d%sk%d'%(i,nm,j)
    return res
CMP=cmp_tts()
for fn in sys.argv[1:]:
    c=load_json(fn); assert check(c)
    gates,outs=c; v=evalc(gates); fam=family(v[M:],6)
    top=[len(fam)-len(restrict(fam,6,{0:x,1:x,2:x})) for x in (0,1)]
    bot=[len(fam)-len(restrict(fam,6,{3:x,4:x,5:x})) for x in (0,1)]
    # cones
    def cone(o):
        s=set(); st=[o]
        while st:
            u=st.pop()
            if u<M or u in s: continue
            s.add(u); st+= [gates[u-M][0],gates[u-M][1]]
        return s
    c0=set().union(*[cone(o) for o in outs[:3]]); c1=set().union(*[cone(o) for o in outs[3:]])
    cm=[]
    for x in range(M,M+len(gates)):
        k=norm(v[x],6)
        if k in CMP: cm.append((CMP[k], 'both' if (x in c0 and x in c1) else ('top' if x in c0 else ('bottom' if x in c1 else 'none'))))
    print(fn,'gates',len(gates),'classes',len(fam),'top-tie kill',top,'bottom-tie kill',bot,'whole-key cmps',cm)
