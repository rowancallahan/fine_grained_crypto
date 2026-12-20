"""Top-tie kill check on the repo circuits (independent evaluator). Layout: wires 0..w-1 = a, w..2w-1 = b (MSB first)."""
import json,sys,itertools
import os
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')+'/'
def tables(c):
    n=c['n']*c['w']; M=1<<n; full=(1<<M)-1
    wires=[]
    for v in range(n):
        t=0
        for m in range(M):
            if (m>>v)&1: t|=1<<m
        wires.append(t)
    for i,j,tt in c['gates']:
        a,b=wires[i],wires[j]; r=0
        for k,(x,y) in enumerate([(0,0),(0,1),(1,0),(1,1)]):
            if tt[2*x+y]:
                r|= (a if x else full^a)&(b if y else full^b)
        wires.append(r)
    return wires,n,full
def norm(t,full): return full^t if t&1 else t
def family(wires,n,full):
    inv=set(norm(w,full) for w in wires[:n]); 
    return {norm(w,full) for w in wires[n:]}-inv-{0}
def restrict(t,n,assign):
    # table over n vars with vars in assign fixed; returns table over same vars ignoring them
    M=1<<n; r=0
    for m in range(M):
        mm=m
        for v,c in assign.items():
            mm=(mm&~(1<<v))|(c<<v)
        if (t>>mm)&1: r|=1<<m
    return r
def N_restricted(fam,n,full,assign):
    inv=set(norm(1<<0,full) for _ in [0])
    atoms=set()
    for v in range(n):
        t=0
        for m in range(1<<n):
            if (m>>v)&1:t|=1<<m
        atoms.add(norm(t,full))
    out=set()
    for t in fam:
        r=norm(restrict(t,n,assign),full)
        if r!=0 and r not in atoms: out.add(r)
    return len(out)
def run(path):
    cs=json.load(open(path)); cs=cs if isinstance(cs,list) else [cs]
    res=[]
    for c in cs:
        wires,n,full=tables(c); fam=family(wires,n,full)
        w=c['w']
        # sanity: outputs sorted
        ks=[]
        for ca in (0,1):
            ks.append(len(fam)-N_restricted(fam,n,full,{0:ca,1:ca}))
        res.append((len(fam),ks))
    return res
def N_res(fam,n,full,assign):
    return N_restricted(fam,n,full,assign)
def analyze(path):
    cs=json.load(open(path)); cs=cs if isinstance(cs,list) else [cs]
    out=[]
    for c in cs:
        wires,n,full=tables(c); fam=family(wires,n,full); w=c['w']
        a0,b0=0,w
        # verify sorted
        def val(m,key):
            v=0
            for lev in range(w): v=2*v+((m>>(key*w+lev))&1)
            return v
        ok=True
        for pos,o in enumerate(c['outputs']):
            key=pos//w; lev=pos%w; t=0
            for m in range(1<<n):
                a,b=val(m,0),val(m,1); x=(min(a,b),max(a,b))[key]; t|=((x>>(w-1-lev))&1)<<m
            if wires[o]!=t: ok=False
        top=[len(fam)-N_res(fam,n,full,{a0:cc,b0:cc}) for cc in (0,1)]
        one=[[len(fam)-N_res(fam,n,full,{t:cc}) for cc in (0,1)] for t in (a0,b0)]
        out.append((ok,len(fam),top,one))
    return out
if __name__=='__main__':
    r=analyze(D+'experiments/circs_2_2_9.json')
    print('w2 count',len(r),'all sort',all(x[0] for x in r),'N',set(x[1] for x in r))
    print('top ties',sorted(set(tuple(x[2]) for x in r)))
    print('single-var kills min over circuits', min(min(min(a) for a in x[3]) for x in r))
    r=analyze(D+'machine/circuits/sort_2_3.json'); print('w3',r)
