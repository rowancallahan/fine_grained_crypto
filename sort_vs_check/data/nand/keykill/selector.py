"""Selector / two-partner tests for NAND key removal. usage: selector.py [seeddir]"""
import sys, glob, json, itertools, time
from kklib import *
SEEDS=sys.argv[1] if len(sys.argv)>1 else '/tmp/claude-0/s/778134310358/scratchpad/mm/'
def circuits():
    out=[];seen=set()
    for f in sorted(glob.glob(SEEDS+'circ_sort_[34]_[23]_*.json')):
        c=from_machine_file(f); out.append((f.split('circ_sort_')[1][:-5],c))
    for f in sorted(glob.glob('out/*.json')):
        d=json.load(open(f)); out.append(('kk_'+f.split('/')[-1][:-5],C(d['n'],d['w'],d['gates'],d['outputs'])))
    r=[]
    for nm,c in out:
        sig=(c.n,c.w,tuple(map(tuple,c.gates)),tuple(c.outputs))
        if sig in seen: continue
        seen.add(sig); r.append((nm,c))
    return r
def restrict_set(c,f,assign):  # assign: {key:c in 0/1}
    for k,b in assign.items(): f=c.restrict(f,k,b)
    return f
def restrict_val(c,f,key,val):  # general constant value (int, MSB first)
    w=c.w
    for j in range(w):
        p=key*w+j; sh=1<<p; b=(val>>(w-1-j))&1
        if b==0: g=f&~c.V[p]; f=g|(g<<sh)
        else: g=f&c.V[p]; f=g|(g>>sh)
    return f
def depends(c,f,key):
    w=c.w
    for j in range(w):
        p=key*w+j; sh=1<<p
        if ((f&~c.V[p])<<sh)&c.M != (f&c.V[p]): return True
    return False
def kdeath(c,cl,A,key,side):
    """dict f->restricted ; dead set (const/atom), merge loss"""
    res={f:c.restrict(f,key,side) for f in cl}
    dead={f for f,g in res.items() if g==0 or g==c.M or g in A}
    img={}
    for f,g in res.items():
        if f not in dead: img.setdefault(g,[]).append(f)
    return res,dead,sum(len(v)-1 for v in img.values())
def run(name,c):
    n,w,N=c.n,c.w,c.N
    cl=c.classes(); A=c.atoms(); mem=list(cl); idx={f:i for i,f in enumerate(mem)}
    outs=[c.tt[o] for o in c.outputs]
    R={}
    # ---------- (1) selectors
    sel_any={k:{} for k in range(n)}   # k -> f -> set of (any literal j)
    sel_ext={k:{} for k in range(n)}   # f -> set of (r,j) hit with extreme tau_r
    sel_b={k:set() for k in range(n)}
    vals=range(1<<w)
    for k in range(n):
        others=[i for i in range(n) if i!=k]
        lit={}
        for j in range(w): lit[c.V[k*w+j]]=j; lit[c.M&~c.V[k*w+j]]=j
        # extreme taus first
        for z in range(n):   # z zeros among others -> output block z == key k
            for zs in itertools.combinations(others,z):
                asg={i:(0 if i in zs else 1) for i in others}
                if True:
                    pass
                for f in mem:
                    g=restrict_set(c,f,asg)
                    if g in lit: sel_ext[k].setdefault(f,set()).add((z,lit[g]))
        # any constants
        for tau in itertools.product(vals,repeat=n-1):
            pass
    # any constants via incremental DFS
    for k in range(n):
        others=[i for i in range(n) if i!=k]
        lit={}
        for j in range(w): lit[c.V[k*w+j]]=j; lit[c.M&~c.V[k*w+j]]=j
        for f in mem:
            stack=[(f,0)]
            hit=set()
            while stack:
                g,d=stack.pop()
                if d==len(others):
                    if g in lit: hit.add(lit[g])
                    continue
                for v in vals: stack.append((restrict_val(c,g,others[d],v),d+1))
            if hit: sel_any[k][f]=hit
        # (b) independence of k, nonconstant, other keys free/0/1
        for f in sel_any[k]:
            ok=False
            for choice in itertools.product((None,0,1),repeat=n-1):
                g=f
                for i,ch in zip(others,choice):
                    if ch is not None: g=c.restrict(g,i,ch)
                if g!=0 and g!=c.M and not depends(c,g,k): ok=True;break
            if ok: sel_b[k].add(f)
    # ---------- death sets
    kd={}
    for k in range(n):
        for s in (0,1): kd[(k,s)]=kdeath(c,cl,A,k,s)
    best=max(kd,key=lambda x:len(kd[x][1])+kd[x][2])
    kill={x:len(kd[x][1])+kd[x][2] for x in kd}
    # selectors vs dead, per (k,c)
    selrows={}
    for (k,s),(res,dead,ml) in kd.items():
        sa=set(sel_any[k]); se=set(sel_ext[k]); sb=sel_b[k]&sa
        # matching (r,j)->dead member via extreme tau
        pairs=[(r,j) for r in range(n) for j in range(w)]
        adj={p:[f for f in dead if p in sel_ext[k].get(f,())] for p in pairs}
        match={}
        def aug(p,seen):
            for f in adj[p]:
                if f in seen: continue
                seen.add(f)
                if f not in match or aug(match[f],seen): match[f]=p; return True
            return False
        m=sum(aug(p,set()) for p in pairs)
        selrows[(k,s)]=dict(kill=kill[(k,s)],dead=len(dead),Msel=len(sa),Msel_ext=len(se),Msel_b=len(sb),
           dead_sel=len(dead&sa),dead_sel_ext=len(dead&se),dead_sel_b=len(dead&sb),match=m,pairs=len(pairs))
    # ---------- (2) two partners
    two={}
    for k in range(n):
        sets=[]  # (i,sigma_tuple, A set of members idx, E-set: members with g|sigma|k=c dead)
        for i in range(n):
            if i==k: continue
            oth=[o for o in range(n) if o not in (k,i)]
            for sg in itertools.product((0,1),repeat=len(oth)):
                asg=dict(zip(oth,sg))
                Aset=set(); gs={}
                for f in mem:
                    g=restrict_set(c,f,asg); gs[f]=g
                    if g==0 or g==c.M or g in A: continue
                    if depends(c,g,k): Aset.add(f)
                sets.append((i,sg,Aset,gs))
        for s in (0,1):
            res,dead,ml=kd[(k,s)]
            # chain check: dead in S => dead in two-key world
            chain_ok=True; Edeadcnt=[]
            for i,sg,Aset,gs in sets:
                for f in dead:
                    g=c.restrict(gs[f],k,s)
                    if not(g==0 or g==c.M or g in A): chain_ok=False
                E={f for f in Aset if (lambda g:(g==0 or g==c.M or g in A))(c.restrict(gs[f],k,s))}
                Edeadcnt.append((len(Aset),len(E),len(Aset&dead),len(E&dead)))
            single=dict(A_min=min(x[0] for x in Edeadcnt),A_max=max(x[0] for x in Edeadcnt),
                        Ad_min=min(x[2] for x in Edeadcnt),Ad_max=max(x[2] for x in Edeadcnt),
                        E_min=min(x[1] for x in Edeadcnt),E_max=max(x[1] for x in Edeadcnt))
            U=[];Ud=[]
            for a,b in itertools.combinations(sets,2):
                if a[0]==b[0]: continue
                u=a[2]|b[2]; U.append(len(u)); Ud.append(len(u&dead))
            two[(k,s)]=dict(chain_ok=chain_ok,**single,U_min=min(U),U_max=max(U),Ud_min=min(Ud),Ud_max=max(Ud),
                            kill=kill[(k,s)],dead=len(dead))
    return dict(selrows=selrows,two=two,best=best,M=len(cl),kill=kill)
if __name__=='__main__':
    t0=time.time(); allr={}
    for name,c in circuits():
        if (c.n,c.w) not in [(3,2),(3,3),(4,2),(4,3)]: continue
        if time.time()-t0>110: print('TIME CAP; skipped',name); break
        r=run(name,c); allr[name]=r
        print(name,(c.n,c.w),'M',r['M'],'t',round(time.time()-t0),flush=True)
    import pickle; pickle.dump(allr,open('/tmp/claude-0/s/778134310358/scratchpad/sel.pkl','wb'))
