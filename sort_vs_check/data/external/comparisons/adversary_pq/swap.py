import itertools,time
from pysat.solvers import Cadical153
def exact(nin,fns,kmax):
    rows=list(itertools.product((0,1),repeat=nin)); R=len(rows)
    for k in range(0,kmax+1):
        s=Cadical153(); n=[0]
        def new(): n[0]+=1; return n[0]
        W=nin+k; val={}
        for w in range(W):
            for ri,r in enumerate(rows):
                v=new(); val[(w,ri)]=v
                if w<nin: s.add_clause([v if r[w] else -v])
        t={g:[new() for _ in range(4)] for g in range(nin,W)}
        for g in range(nin,W):
            sel={(j1,j2):new() for j1 in range(g) for j2 in range(j1+1,g)}
            s.add_clause(list(sel.values()))
            for (j1,j2),v in sel.items():
                for ri in range(R):
                    for x in (0,1):
                        for y in (0,1):
                            base=[-v,(-val[(j1,ri)] if x else val[(j1,ri)]),(-val[(j2,ri)] if y else val[(j2,ri)])]
                            s.add_clause(base+[-val[(g,ri)],t[g][2*x+y]]); s.add_clause(base+[val[(g,ri)],-t[g][2*x+y]])
        for f in fns:
            sel=[new() for _ in range(W)]; s.add_clause(sel)
            for w in range(W):
                for ri,r in enumerate(rows):
                    s.add_clause([-sel[w], val[(w,ri)] if f(r) else -val[(w,ri)]])
        if s.solve(): return k
# swap: inputs a,c,s : o0 = s?c:a ; o2 = s?a:c
print('swap2 (a,c,s):',exact(3,[lambda r:r[1] if r[2] else r[0], lambda r:r[0] if r[2] else r[1]],8))
# residual pieces: o0=a0&c1, o2=a0|c1 trivially 2.
