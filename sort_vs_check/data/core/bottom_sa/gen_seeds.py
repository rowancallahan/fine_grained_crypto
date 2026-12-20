"""Seed circuits (kf format) for two keys, width W.
ripple: LSB-first comparator t; min_j = a_j xor (~C and x_j), max_j = min_j xor x_j, C = [a <= b].
prefix: MSB-first: e = running equality, gt = running [a > b]; C = gt; same muxes."""
import json, sys
XOR=(0,1,1,0); AND=(0,0,0,1); OR=(0,1,1,1); ANDN=(0,0,1,0)  # ANDN(u,v) = u and not v
def ripple(W):
    g=[]; nid=[2*W]
    def add(u,v,o): g.append([u,v,list(o)]); nid[0]+=1; return nid[0]-1
    a=lambda j:j; b=lambda j:W+j
    x=[add(a(j),b(j),XOR) for j in range(W)]
    t=add(b(W-1),a(W-1),ANDN)          # t = b and not a  -> [a < b] at bottom (strict)
    for j in range(W-2,-1,-1):
        bt=add(b(j),t,XOR); m=add(x[j],bt,AND); t=add(t,m,XOR)   # t_j = x_j ? b_j : t
    C=t  # C = [a < b]
    outs_min=[];outs_max=[]
    for j in range(W):
        s_=add(x[j],C,ANDN)            # x_j and not C : swap when not (a<b)
        mn=add(a(j),s_,XOR)            # min_j
        mx=add(mn,x[j],XOR)
        outs_min.append(mn); outs_max.append(mx)
    return {'kind':'sort','n':2,'w':W,'gates':g,'outputs':outs_min+outs_max}
def prefix(W):
    g=[]; nid=[2*W]
    def add(u,v,o): g.append([u,v,list(o)]); nid[0]+=1; return nid[0]-1
    a=lambda j:j; b=lambda j:W+j
    x=[add(a(j),b(j),XOR) for j in range(W)]
    gt=add(a(0),b(0),ANDN); eq=None
    for j in range(1,W):
        e = (x[0] if j==1 else eq)
        # eq_j = eq_{j-1} and not x_{j-1}; with eq written as "not-equal so far" ne
        ne = e if j==1 else eq
        gj=add(a(j),b(j),ANDN)
        h=add(gj,ne,ANDN)              # gj and not ne
        gt=add(gt,h,OR)
        if j<W-1: eq=add(ne,x[j],OR)   # ne_{j} = ne or x_j
    C=gt                               # C = [a > b]: swap
    outs_min=[];outs_max=[]
    for j in range(W):
        s_=add(x[j],C,AND); mn=add(a(j),s_,XOR); mx=add(mn,x[j],XOR)
        outs_min.append(mn); outs_max.append(mx)
    return {'kind':'sort','n':2,'w':W,'gates':g,'outputs':outs_min+outs_max}
for W in (2,3,4):
    json.dump(ripple(W),open(f'bottom_sa/ripple_{W}.json','w')); json.dump(prefix(W),open(f'bottom_sa/prefix_{W}.json','w'))
