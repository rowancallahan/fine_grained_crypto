"""Plain (unmasked) sorting-network family variants: best max-loss over extreme key fixings."""
import sys, itertools, random
sys.path.insert(0,'.')
import kf
from kf import B, AND, OR, XOR
ANDN=(0,0,1,0)  # a&~b
def comp_a(bd,A,Bk):   # kf's: 7w-2
    return kf.comparator(bd,A,Bk)
def comp_mux(bd,A,Bk):
    # gt via lsb-first chain, min/max by mux: min = a xor (g&(a xor b))
    w=len(A)
    if w==1: return [bd.add(AND,A[0],Bk[0])],[bd.add(OR,A[0],Bk[0])]
    t=[bd.add(XOR,A[j],Bk[j]) for j in range(w)]
    # eq-prefix e_j = AND of ~t_i for i<=j ... use gt = OR_j (a_j&~b_j&eqprefix_{j-1})
    gt=None; eq=None
    for j in range(w):
        d=bd.add(ANDN,A[j],Bk[j])
        term=d if eq is None else bd.add(AND,d,eq)
        gt=term if gt is None else bd.add(OR,gt,term)
        if j<w-1:
            ne=bd.add((1,0,0,0),A[j],Bk[j])   # xnor
            eq=ne if eq is None else bd.add(AND,eq,ne)
    p=[bd.add(AND,gt,t[j]) for j in range(w)]
    return [bd.add(XOR,A[j],p[j]) for j in range(w)],[bd.add(XOR,Bk[j],p[j]) for j in range(w)]
def comp_sel(bd,A,Bk):
    # mux selection form: min_j = (g&b_j)|(~g&a_j) via xor trick
    w=len(A)
    if w==1: return [bd.add(AND,A[0],Bk[0])],[bd.add(OR,A[0],Bk[0])]
    gt=bd.add(ANDN,A[w-1],Bk[w-1])
    for j in range(w-2,-1,-1):
        t=bd.add(XOR,A[j],Bk[j]); u=bd.add(ANDN,A[j],Bk[j])
        gt=bd.add(OR,u,bd.add((0,0,1,0),gt,t))  # u | (gt & ~t)
    mn=[];mx=[]
    for j in range(w):
        d=bd.add(XOR,A[j],Bk[j]); p=bd.add(AND,gt,d)
        mn.append(bd.add(XOR,A[j],p)); mx.append(bd.add(XOR,Bk[j],p))
    return mn,mx
def sorter(n,w,comp,net):
    bd=B(n,w); K=[[i*w+j for j in range(w)] for i in range(n)]
    for a,b in net: K[a],K[b]=comp(bd,K[a],K[b])
    return {'n':n,'w':w,'gates':bd.g,'outputs':[x for k in K for x in k]}
if __name__=='__main__':
    nets={2:[[(0,1)]],3:[[(0,1),(1,2),(0,1)],[(0,2),(0,1),(1,2)],[(1,2),(0,1),(1,2)],[(0,1),(0,2),(1,2)]],
          4:[kf.NETS[4],[(0,2),(1,3),(0,1),(2,3),(1,2)]]}
    for n,w in [(2,2),(2,3),(3,2),(3,3),(4,2)]:
        best=None
        for net in nets[n]:
            for cn,comp in (('a',comp_a),('mux',comp_mux),('sel',comp_sel)):
                c=sorter(n,w,comp,net); cols=kf.evaluate(c)
                if not kf.sort_ok(c,cols): print('bad',cn); continue
                ls=[]
                for k in range(n):
                    for val in (0,(1<<w)-1):
                        a,b=kf.loss(c,cols,kf.keyfix(c,cols,k,val)); ls.append(a-b)
                r=(max(ls),min(ls),cn,net,len(c['gates']),ls)
                if best is None or r[0]<best[0]: best=r; bc=c
        print((n,w),'best plain max',best)
        import json; json.dump(bc,open(f'plain_{n}_{w}.json','w'))
