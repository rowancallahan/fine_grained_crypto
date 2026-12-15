import sys
exec(open('cnt4.py').read().split("K=7")[0])
K=7
def cands2(L): return {c for c in cands(L) if img(c) in F}
tot=0; cc=0
def dfs(f,L):
    global tot,cc
    tot+=1
    if lost(L)>1: return True
    if O<=set(L): return False
    if len(O-set(L))>f: return True
    if f==0: return True
    cs=cands(L); cc+=len(cs)
    return all(dfs(f-1,(c,)+L) for c in cs if img(c) in F)
print(dfs(K,()),tot,cc)
