import itertools, json, sys
# circuits: dict n,w,gates[(tab,a,b)],outputs. wire i*w+j = bit j (0=MSB) of key i.
def load(fn):
    c=json.load(open(fn)); return c['n'],c['w'],[tuple(g) for g in c['gates']],c['outputs']
class B:
    def __init__(s,n,w): s.n,s.w=n,w; s.g=[]; s.N=n*w
    def gate(s,tab,a,b): s.g.append((tab,a,b)); return s.N+len(s.g)-1
    def X(s,a,b): return s.gate((0,1,1,0),a,b)
    def A(s,a,b): return s.gate((0,0,0,1),a,b)
    def O(s,a,b): return s.gate((0,1,1,1),a,b)
    def ANB(s,a,b): return s.gate((0,0,1,0),a,b)  # a & ~b  (idx 2a+b: a=1,b=0 ->2)
def build(w,design,order=((0,1),(0,2),(1,2))):
    """3-key sorter from 3 compare-exchange; wire ids: keys held in lists."""
    b=B(3,w); keys=[[i*w+j for j in range(w)] for i in range(3)]
    tag={}  # gate -> 'cmp' or 'route'
    def mark(t,start):
        for g in range(start,b.N+len(b.g)): tag[g]=t
    for (i,j) in order:
        x,y=keys[i],keys[j]  # want x<=y after: swap if x>y
        st=b.N+len(b.g)
        d=[b.X(x[k],y[k]) for k in range(w)]
        if design=='ripple':       # LSB first: g = d? x : g_next  (x>y at first differing bit)
            g=None
            for k in range(w-1,-1,-1):
                if g is None: g=b.ANB(x[k],y[k])
                else:
                    t=b.X(x[k],g); u=b.A(d[k],t); g=b.X(g,u)
        else:                       # prefix: MSB first equality chain
            e=None; g=None
            for k in range(w):
                f=b.ANB(x[k],y[k])        # x>y at bit k (given prefix equal)
                if e is None: g=f; e=b.gate((1,0,0,1),x[k],y[k]) if k<w-1 else None   # xnor
                else:
                    h=b.A(e,f); g=b.O(g,h)
                    if k<w-1:
                        ne=b.gate((1,0,0,1),x[k],y[k]); e=b.A(e,ne)
        mark('cmp',st)
        st=b.N+len(b.g)
        nx,ny=[],[]
        for k in range(w):
            t=b.A(g,d[k]); nx.append(b.X(x[k],t)); ny.append(b.X(y[k],t))
        mark('route',st)
        keys[i],keys[j]=nx,ny
    outs=[o for kk in keys for o in kk]
    return b.N,w,b.g,outs,tag
def tt_inputs(nv):
    # truth tables as python ints over 2^nv rows
    R=1<<nv; full=(1<<R)-1; tabs=[]
    for v in range(nv):
        t=0
        for r in range(R):
            if (r>>v)&1: t|=1<<r
        tabs.append(t)
    return tabs,full
def evaluate(n,w,gates,sub,free):
    """sub: dict input var -> ('v',freeindex,neg) or ('c',val); free = number of free vars.
       returns list of tt for all wires + atoms set"""
    tabs,full=tt_inputs(free); N=n*w
    wires=[]
    for i in range(N):
        s=sub.get(i)
        if s[0]=='c': wires.append(full if s[1] else 0)
        else: wires.append(tabs[s[1]]^(full if s[2] else 0))
    for tab,a,b in gates:
        A,Bv=wires[a],wires[b]; r=0
        for x in (0,1):
            for y in (0,1):
                if tab[2*x+y]:
                    m=(A if x else full^A)&(Bv if y else full^Bv); r|=m
        wires.append(r)
    return wires,tabs,full
def restrict(n,w,L,x,y,p,q):
    """loner key L; pair x,y; y:=x for bits<p, y_p:=~x_p (p=None: y:=x fully); loner z: z_i:=x_i i<q, z_q:=~x_q.  q<p."""
    z=[k for k in range(3) if k not in (x,y)][0] if L is None else L
    sub={}; fv=0; idx={}
    def v(key,bit):
        return key*w+bit
    # free var assignment: all bits of x; y bits >p (or none if p None); z bits >q
    for bit in range(w): idx[v(x,bit)]=fv; sub[v(x,bit)]=('v',fv,0); fv+=1
    for bit in range(w):
        if p is None or bit<p: sub[v(y,bit)]=('v',idx[v(x,bit)],0)
        elif bit==p: sub[v(y,bit)]=('v',idx[v(x,bit)],1)
        else: idx[v(y,bit)]=fv; sub[v(y,bit)]=('v',fv,0); fv+=1
    for bit in range(w):
        if bit<q: sub[v(z,bit)]=('v',idx[v(x,bit)],0)
        elif bit==q: sub[v(z,bit)]=('v',idx[v(x,bit)],1)
        else: idx[v(z,bit)]=fv; sub[v(z,bit)]=('v',fv,0); fv+=1
    return sub,fv
def alive(n,w,gates,sub,fv):
    wires,tabs,full=evaluate(n,w,gates,sub,fv)
    N=n*w; atoms={0,full}|set(tabs)|{full^t for t in tabs}
    al=set(g for g in range(len(gates)) if wires[N+g] not in atoms)
    # classes up to complement among alive
    cl=set(min(wires[N+g],full^wires[N+g]) for g in al)
    return al,len(cl)
def check_sorter(n,w,gates,outs):
    import itertools
    N=n*w; bad=0
    for bits in itertools.product((0,1),repeat=N):
        v=list(bits)
        for tab,a,b in gates: v.append(tab[2*v[a]+v[b]])
        ks=sorted(int(''.join(map(str,bits[i*w:(i+1)*w])),2) for i in range(n))
        exp=[(ks[i]>>(w-1-j))&1 for i in range(n) for j in range(w)]
        if [v[o] for o in outs]!=exp: bad+=1
    return bad
if __name__=='__main__':
    pass

def observable(n,w,gates,outs,sub,fv):
    wires,tabs,full=evaluate(n,w,gates,sub,fv); N=n*w
    outsT=[wires[o] for o in outs]
    # recompute with flip of gate g
    obs=set()
    for g in range(len(gates)):
        ws=list(wires[:N+g+1]); ws[N+g]^=full
        for tab,a,b in gates[g+1:]:
            A,Bv=ws[a],ws[b]; r=0
            for x in (0,1):
                for y in (0,1):
                    if tab[2*x+y]: r|=(A if x else full^A)&(Bv if y else full^Bv)
            ws.append(r)
        if any(ws[o]!=wires[o] for o in outs): obs.add(g)
    return obs
def residual_predicted_ok(n,w,gates,outs,L,x,y,p,q):
    """check restricted sorter outputs equal routing prediction"""
    sub,fv=restrict(n,w,L,x,y,p,q)
    wires,tabs,full=evaluate(n,w,gates,sub,fv)
    # free var index of key bits
    a=[tabs[i] for i in range(w)]  # x bits are free vars 0..w-1
    # y bit i
    def bit(key,i):
        return wires[key*w+i]
    # keys' restricted bit wires
    ok=True
    for r in range(1<<fv):
        K=[[ (wires[k*w+i]>>r)&1 for i in range(w)] for k in range(3)]
        vals=sorted(int(''.join(map(str,kk)),2) for kk in K)
        exp=[(vals[i]>>(w-1-j))&1 for i in range(3) for j in range(w)]
        got=[(wires[o]>>r)&1 for o in outs]
        if exp!=got: ok=False
    return ok
