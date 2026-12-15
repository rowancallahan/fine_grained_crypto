from sch import *
for w in range(2,6):
    f=LE(w); n=2*w
    names=[f"a{i}" for i in range(w)]+[f"b{i}" for i in range(w)]
    cnt={}
    for i in range(n):
        for j in range(i+1,n):
            s=set()
            for ci in (0,1):
                for cj in (0,1):
                    s.add(np.take(np.take(f,cj,axis=j),ci,axis=i).tobytes())
            cnt[(names[i],names[j])]=len(s)
    print(w,"pairs with <3:",[k for k,v in cnt.items() if v<3],"min",min(cnt.values()))
    # single restrictions: which preserve Q23 on all pairs
    res=[]
    for i in range(n):
        for c in (0,1):
            r=restrict(f,i,c)
            res.append((names[i],c,len(pairprop(r))))
    print("  single restr #bad pairs:",res)
    # two-top a0=a1=1
    if w>=3:
        r=restrict(restrict(f,0,1),0,1)   # a0=1 then a1 (now axis 0)=1
        names2=[f"a{i}" for i in range(2,w)]+[f"b{i}" for i in range(w)]
        print("  a0=a1=1 bad pairs:",[(names2[i],names2[j],s) for i,j,s in pairprop(r)][:10], "n bad",len(pairprop(r)))
