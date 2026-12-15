import sys, json, itertools
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import *
D='/home/user/fine_grained_crypto/sort_vs_check/data/nand3/'
def supp(f,N): return {i for i in range(N) if cof(f,i,0,N)!=cof(f,i,1,N)}
def run(c):
    w=c.w;N=c.N;F=gate_funcs(c);full=ntt(N)
    best=None; bestkill=0; rows={}
    for r in range(3):
        for s in range(3):
            if s==r: continue
            for v in (0,1):
                fs={s*w+j:v for j in range(w)}
                Rs=[restrict_fix(f,fs,N) for f in F]
                atoms_s={0,full}|{var_tt(N,k) for k in range(N) if k not in fs}
                NFs=len({x for x in Rs if x not in atoms_s})
                rv={r*w+j for j in range(w)}
                Fidx=[k for k,x in enumerate(Rs) if x not in atoms_s and supp(x,N)&rv]
                for cc in (0,1):
                    fr={r*w+j:cc for j in range(w)}
                    both={**fs,**fr}
                    atoms_b={0,full}|{var_tt(N,k) for k in range(N) if k not in both}
                    seen=set(); die=0; Fs=set(Fidx)
                    for k,f in enumerate(F):
                        x=restrict_fix(f,both,N)
                        d = x in atoms_b or x in seen
                        if x not in atoms_b: seen.add(x)
                        if d and k in Fs: die+=1
                    rows[(r,s,v,cc)]=(die,len(Fidx),NFs)
    NF=len(F)
    kills={}
    for r in range(3):
        for cc in (0,1):
            fr={r*w+j:cc for j in range(w)}
            kills[(r,cc)]=NF-nf_fix(F,N,fr)
    return rows,kills
if __name__=='__main__':
    recs=[json.loads(l) for l in open(D+'pool.jsonl')]
    for w in (1,2,3,4):
        cs=[Circ(d['w'],d['gates'],d['outs'],d['mask']) for d in recs if d['w']==w and d['mask']==0]
        if w==1: cs=cs[:3000]
        mn=None; mk=10**9; mkb=None
        for c in cs:
            rows,kills=run(c)
            b=max(rows.items(),key=lambda kv:kv[1][0])
            if mn is None or b[1][0]<mn[1][0]: mn=(b[0],b[1],c.size())
            mk=min(mk,max(kills.values()))
        print(f'w={w} circuits={len(cs)} 5w-1={5*w-1}: min over circuits of best #F dying={mn[1][0]} (r,s,v,c)={mn[0]} |F|={mn[1][1]} NF(S_s)={mn[1][2]} size={mn[2]}; min over circuits of best plain kill(key r:=c)={mk}',flush=True)
