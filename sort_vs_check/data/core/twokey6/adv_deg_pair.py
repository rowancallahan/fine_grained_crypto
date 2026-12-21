"""SAT attack on DegSix: an r-gate SORT(2,w) circuit (distinct classes, every gate used) with D_j(c) <= K for EVERY j, c.
D_j(c) = gates with an input constant on the tie cube, or with two inputs equal/complementary there.
usage: adv_deg.py w r K T"""
import sys,time,os; sys.path.insert(0,'../crazy')
import lib
from pysat.card import CardEnc
from tk import fam_of
w,r,K,T=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
n,outs=lib.spec_sort(2,w); R=1<<n
def extra(P,X,cl,n,r):
    def val(v,t):
        if v<n: return bool((t>>v)&1)
        if t==0: return False
        return X(v,t)
    nodes=range(n+r)
    for j in [int(x) for x in os.environ.get("PAIRS",",".join(map(str,range(w)))).split(",")]:
        for c in (0,1):
            D=[t for t in range(R) if ((t>>(2*j))&1)==c and ((t>>(2*j+1))&1)==c]
            tag=(j,c)
            def lit(v,t,pos):  # literal "v_t == pos" as clause item, or True/False
                x=val(v,t)
                if isinstance(x,bool): return x==pos
                return x if pos else -x
            # const(v): cz <- all false, co <- all true
            CONST={}
            for v in nodes:
                A=P.id(('const',tag,v)); CONST[v]=A
                for pos in (False,True):
                    items=[lit(v,t,not pos) for t in D]   # if all equal pos, every item false
                    if True in items: continue
                    cl.append([A]+[i for i in items if i is not False])
            # eq / neq of pairs
            EQ={}
            for a in nodes:
                for b in nodes:
                    if b<=a: continue
                    for kind in ('eq','neq'):
                        E=P.id((kind,tag,a,b)); EQ[(a,b,kind)]=E
                        ds=[]
                        trivially_violated=False
                        for t in D:
                            xa,xb=val(a,t),val(b,t)
                            # d_t -> (differ) for eq ; d_t -> (agree) for neq
                            want_diff = (kind=='eq')
                            if isinstance(xa,bool) and isinstance(xb,bool):
                                if (xa!=xb)==want_diff: trivially_violated=True; break
                                continue
                            d=P.id(('d',kind,tag,a,b,t)); ds.append(d)
                            if isinstance(xa,bool) or isinstance(xb,bool):
                                cst,x=(xa,xb) if isinstance(xa,bool) else (xb,xa)
                                # differ: x != cst ; agree: x == cst
                                tgt = (not cst) if want_diff else cst
                                cl.append([-d, x if tgt else -x])
                            else:
                                if want_diff: cl.append([-d,xa,xb]); cl.append([-d,-xa,-xb])
                                else: cl.append([-d,xa,-xb]); cl.append([-d,-xa,xb])
                        if trivially_violated: continue
                        cl.append([E]+ds)
            degs=[]
            for g in range(n,n+r):
                dg=P.id(('deg',tag,g)); degs.append(dg)
                for b in range(g):
                    for a in range(b):
                        s=P.id(('s',g,a,b))
                        for A in (CONST[a],CONST[b],EQ[(a,b,'eq')],EQ[(a,b,'neq')]):
                            cl.append([-s,-A,dg])
            cl.extend(CardEnc.atmost(lits=degs,bound=K,vpool=P).clauses)
t0=time.time()
res,st=lib.synth(n,r,outs,count=1,tlimit=T,extra=extra)
print(f'adv_deg w={w} r={r} K={K}: found {len(res)} status {st} time {time.time()-t0:.1f}',flush=True)
for gates,f,oi in res: print(' gates',gates)
