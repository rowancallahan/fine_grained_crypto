import json,glob,sys,itertools,os
D='/home/user/fine_grained_crypto/.claude/worktrees/agent-a8c4fce32ede25a90/sort_vs_check/data/nand/'
def projs(N):
    R=1<<N; full=(1<<R)-1
    ins=[]
    for p in range(N):
        t=0
        for x in range(R):
            if (x>>p)&1: t|=1<<x
        ins.append(t)
    return ins,full
def load_txt(f):
    L=open(f).read().split('\n'); n,w,g,no=map(int,L[0].split()); outs=list(map(int,L[1].split()))
    return n,w,[tuple(map(int,L[2+i].split())) for i in range(g)],outs
def evalc(N,gates,ins,full):
    v=list(ins)
    for a,b in gates: v.append(full^(v[a]&v[b]))
    return v
def keyvals(x,n,w):
    return [sum(((x>>(i*w+j))&1)<<(w-1-j) for j in range(w)) for i in range(n)]
def verify(n,w,gates,outs):
    N=n*w; ins,full=projs(N); v=evalc(N,gates,ins,full)
    for x in range(1<<N):
        ks=sorted(keyvals(x,n,w))
        for i in range(n):
            for j in range(w):
                if (v[outs[i*w+j]]>>x)&1 != (ks[i]>>(w-1-j))&1: return False
    return True
def depends(t,p,N):
    s=1<<p; R=1<<N
    # mask of rows with bit p =0
    m=0
    blk=((1<<s)-1)
    for base in range(0,R,2*s): m|=blk<<base
    return ((t&m)<<s)!=(t&(m<<s))
def analyze(n,w,gates,outs,name):
    N=n*w; ins,full=projs(N); v=evalc(N,gates,ins,full)
    # live
    live=set(); st=list(outs)
    while st:
        x=st.pop()
        if x in live: continue
        live.add(x)
        if x>=N: st+=list(gates[x-N])
    lg=[x for x in live if x>=N]
    funcs={}
    for x in lg: funcs.setdefault(v[x],x)
    atoms={0,full}|set(ins)
    mem=[f for f in funcs if f not in atoms]   # non-atom members (NF)
    # full-cube restricted evaluation per pair
    res={}
    for i in range(n-1):
        M=2*w; ins2,full2=projs(M)
        fixed=[]
        base=[]
        for k in range(n):
            for j in range(w):
                if k<i: base.append(0)
                elif k>i+1: base.append(full2)
                else: base.append(ins2[(k-i)*w+j])
        vv=evalc(N,gates,base,full2)
        # map member full tt -> restricted tt via wire
        rest={}
        for f,x in funcs.items(): rest[f]=vv[x]
        atoms2={0,full2}|set(ins2)
        A={};B=set();S=set();Skey={0:set(),1:set()}
        for f in mem:
            r=rest[f]
            if r in atoms2: continue
            A[f]=r
            dk=[any(depends(r,k*w+j,M) for j in range(w)) for k in (0,1)]
            if dk[0] and dk[1]: B.add(f)
            else:
                S.add(f); Skey[0 if dk[0] else 1].add(f)  # dk both False => const but excluded; negated-literals have dk true
        res[i]=(A,B,S,Skey)
    return dict(name=name,n=n,w=w,size=len(gates),live=len(lg),members=len(mem),res=res,mem=mem,funcs=funcs,ins=ins)
def report(a):
    n,w=a['n'],a['w']; res=a['res']
    chk=(n-1)*(5*w-3)+2*(n-2)
    out=[f"== {a['name']} n={n} w={w} gates={a['size']} live={a['live']} NF={a['members']} checker={chk} 5w-1={5*w-1}"]
    As=[set(res[i][0]) for i in res]; Bs=[res[i][1] for i in res]; Ss=[res[i][3] for i in res]
    out.append("  per pair (|A|,|B both|,|S single lo-key|,|S single hi-key|): "+" ".join(f"({len(res[i][0])},{len(res[i][1])},{len(res[i][3][0])},{len(res[i][3][1])})" for i in res))
    # B-overlaps
    ov=[]
    for i in range(len(Bs)-1):
        ov.append((len(Bs[i]&Bs[i+1]), len(As[i]&As[i+1]), len(Bs[i]&As[i+1]),len(As[i]&Bs[i+1])))
    out.append("  adjacent overlaps (B∩B, A∩A, B_i∩A_{i+1}, A_i∩B_{i+1}): "+str(ov))
    anyB=[len(Bs[i]&Bs[j]) for i in range(len(Bs)) for j in range(i+1,len(Bs))]
    out.append("  all-pairs B∩B: "+str(anyB))
    # (ii) single-key members of key k: hi-key of pair(k-1,k) vs lo-key of pair (k,k+1)
    sh=[]
    for k in range(1,n-1):
        h=Ss[k-1][1]; l=Ss[k][0]
        sh.append((k,len(h),len(l),len(h&l),len(h|l)))
    out.append("  key k single-key: (k,|hi of pair k-1,k|,|lo of pair k,k+1|,common,union): "+str(sh))
    U=set().union(*As); sumA=sum(len(x) for x in As)
    out.append(f"  sumA={sumA} unionA={len(U)} sumB={sum(len(b) for b in Bs)} unionB={len(set().union(*Bs))} dead_for_all_adjacent={a['members']-len(U)}")
    # accounting bound: sum B_i (if disjoint) + union of single
    SU=set().union(*[res[i][2] for i in res])
    out.append(f"  acct: unionB+unionS={len(set().union(*Bs))+len(SU)} (S∩B overlap={len(SU&set().union(*Bs))})")
    # classify dead by support
    dead=[f for f in a['mem'] if f not in U]
    out.append("  dead members: "+str(len(dead)))
    return "\n".join(out)
if __name__=='__main__':
    C=[]
    for f in sorted(glob.glob(D+'width/out/*.txt')+glob.glob(D+'width/init/*.txt')):
        try: n,w,g,o=load_txt(f)
        except Exception as e: continue
        if n*w>12: continue
        C.append((os.path.basename(f),n,w,g,o))
    for f in sorted(glob.glob(D+'keystep_adv/best_*.json')+glob.glob(D+'keystep_adv/anneal_*.json')):
        d=json.load(open(f))
        if not isinstance(d.get('gates'),list): continue
        if d['n']*d['w']>12: continue
        C.append((os.path.basename(f),d['n'],d['w'],[tuple(g) for g in d['gates']],d['outputs']))
    for l in open(D+'results.jsonl'):
        d=json.loads(l)
        if d['kind']!='sort': continue
        for t,c in enumerate(d['circuits'][:int(sys.argv[1]) if len(sys.argv)>1 else 3]):
            C.append((f"SAT_sort_{d['n']}_{d['w']}#{t}",d['n'],d['w'],[tuple(g) for g in c['gates']],c['outputs']))
    for nm,n,w,g,o in C:
        if not verify(n,w,g,o): print("NOT SORTER",nm,n,w); continue
        print(report(analyze(n,w,g,o,nm)),flush=True)
