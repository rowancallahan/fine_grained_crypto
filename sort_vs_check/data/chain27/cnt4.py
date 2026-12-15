import sys,pickle
n=4; N=16; M=0xFFFF
def proj(i): return sum(1<<x for x in range(N) if (x>>i)&1)
V=[proj(i) for i in range(n)]
def norm(f): return f^M if f&1 else f
triv={norm(a) for a in [0,M]+V+[M^v for v in V]}
def cands(L):
    base=V+list(L); out=set()
    for i in range(len(base)):
        for j in range(i+1,len(base)):
            u,v=base[i],base[j]
            for su in (0,M):
                for sv in (0,M):
                    out.add(norm((u&0xFFFF^su)&(v^sv)))
            out.add(norm(u^v))
    return {c for c in out if c not in triv and c not in L}
def n8(f): return f^0xFF if f&1 else f
def img(f): return n8(f&0xFF)
triv8={n8(x) for x in (0,0xFF,0xAA,0xCC,0xF0,0x55,0x33,0x0F)}
b,c,a,t=V
AND3=a&b&c; OR3=a|b|c; MAJ=(a&b)|(a&c)|(b&c)
o1=(t&b&c)|((M^t)&AND3); o2=(t&(b|c))|((M^t)&MAJ); o3=(t&a)|((M^t)&OR3)
O={norm(o1),norm(o2),norm(o3)}
Fs=pickle.load(open('fam3_6.pkl','rb'))
fi=int(sys.argv[1]); useO=int(sys.argv[2])
F=set(Fs[fi])|triv8
def lost(L):
    s={img(x) for x in L}-triv8
    return len(L)-len(s)
def bad(L): return any(img(x) not in F for x in L) or lost(L)>1
K=7
level=[()]; tot=0; found=False
def dfs(f,L):
    global tot
    tot+=1
    if bad(L): return True
    if O<=set(L): return False
    if useO and len(O-set(L))>f: return True
    if f==0: return True
    return all(dfs(f-1,(c,)+L) for c in cands(L))
print(dfs(K,()),tot)
