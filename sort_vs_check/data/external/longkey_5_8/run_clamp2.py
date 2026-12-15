import sys; sys.path.insert(0,'.')
import build, outcount2
w=8
for n,a in [(3,[2]),(4,[2,3]),(5,[90,174,191]),(5,[64,128,191]),(8,[58,94,128,138,173,185]),(8,[36,73,109,146,182,219])]:
    if n==3 and False: pass
    ww = 8 if n>=5 else 3
    if n<5:
        a=[v%8 for v in a]; a=sorted(set(a)); 
        if len(a)!=n-2: continue
    c = build.clamp2(a,n,ww)
    print(n,ww,a,"clamp2 construction NF",c,"outputs LB",outcount2.nclass(a,n,ww),"nw",n*ww,flush=True)
