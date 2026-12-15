import sys, json, itertools, numpy as np
D='/home/user/fine_grained_crypto/.claude/worktrees/agent-a4f77d7f97d118709/sort_vs_check/data/machine/circuits/'
def classes(d, fix):
    n,W=d['n'],d['w']; N=n*W
    free=[(i,j) for i in range(n) for j in range(W) if (i,j) not in fix]; NI=len(free); R=1<<NI
    r=np.arange(R,dtype=np.uint32)
    bit={}
    for t,f in enumerate(free): bit[f]=((r>>(NI-1-t))&1).astype(np.uint8)
    cols=[]
    for p in range(N):
        i,j=divmod(p,W)
        cols.append(np.full(R,fix[(i,j)],np.uint8) if (i,j) in fix else bit[(i,j)])
    for a,b,f in d['gates']:
        tab=np.array(f,dtype=np.uint8); cols.append(tab[2*cols[a].astype(np.int64)+cols[b]])
    outs=d.get('outputs') or list(range(len(cols)-N,len(cols)))
    need=set(); st=list(outs)
    while st:
        x=st.pop()
        if x<N or x in need: continue
        need.add(x); a,b,_=d['gates'][x-N]; st+=[a,b]
    def norm(c): return c.tobytes() if c[0]==0 else (1-c).tobytes()
    lits={norm(cols[p]) for p in range(N)}
    cls={norm(cols[x]) for x in need if 0<cols[x].sum()<R}
    return len(cls-lits), len(need)
if __name__=='__main__':
    w=int(sys.argv[1]); d=json.load(open(D+f'sort_3_{w}.json'))
    base,g=classes(d,{}); print('w',w,'gates',d['size'],'N',base)
    for k in range(1,min(w,int(sys.argv[2]))+1):
        best=None
        for cs in itertools.product([0,1],repeat=k):   # constant per level, all 3 keys
            fix={(i,j):cs[j] for i in range(3) for j in range(k)}
            c,_=classes(d,fix); loss=base-c
            if best is None or loss>best[0]: best=(loss,cs,c)
        print(' all3 top',k,'bits: max loss',best[0],'pattern',best[1],'resid',best[2],'  8k=',8*k)
