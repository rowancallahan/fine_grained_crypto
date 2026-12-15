import json,sys,itertools
from nw import *
def b2fam(N,gates,ov):
    ins,full=tts(N); ins=list(ins)
    for p,c in ov.items(): ins[p]=full if c else 0
    val=list(ins)
    for a,b,tt in gates:
        o=0
        for k,(p,q) in enumerate(((0,0),(0,1),(1,0),(1,1))):
            if tt[k]: o|=(val[a] if p else full^val[a])&(val[b] if q else full^val[b])
        val.append(o)
    atoms={0,full}|set(ins); lit=atoms|{full^a for a in atoms}
    return len({min(x,full^x) for x in val[N:] if x not in lit})
for f in sys.argv[1:]:
    d=json.load(open('../../'+f)); n,w=d['n'],d['w']; N=n*w
    g=[(x[1],x[2],x[0]) if isinstance(x[0],list) else tuple(x) for x in d['gates']]
    N0=b2fam(N,g,{})
    def col(j,pat): return {i*w+j:pat[i] for i in range(n)}
    msb=max(N0-b2fam(N,g,col(0,(c,)*n)) for c in (0,1))
    lsb=max(N0-b2fam(N,g,col(w-1,p)) for p in itertools.product((0,1),repeat=n))
    print(f,'n=%d w=%d b2gates=%d N=%d MSBkill=%d LSBkill=%d 4(n-1)=%d 2n=%d'%(n,w,len(g),N0,msb,lsb,4*(n-1),2*n),flush=True)
