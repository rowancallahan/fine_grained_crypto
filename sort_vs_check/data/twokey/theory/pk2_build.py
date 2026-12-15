"""Explicit sorter constructions (gate lists) over (n keys, w bits); var i*w+j = key i bit j (MSB first)."""
AND=(0,0,0,1); OR=(0,1,1,1); XOR=(0,1,1,0); ANDN=(0,0,1,0)  # A & ~B
NOT_A_AND_B=(0,1,0,0)
class B:
    def __init__(s, V): s.V=V; s.g=[]; s.cache={}
    def add(s, op, a, b):
        k=(op,a,b)
        if k in s.cache: return s.cache[k]
        s.g.append((op,a,b)); r=s.V+len(s.g)-1; s.cache[k]=r; return r
    def AND(s,a,b): return s.add(AND,a,b)
    def OR(s,a,b): return s.add(OR,a,b)
    def XOR(s,a,b): return s.add(XOR,a,b)
    def GT(s,a,b): return s.add(ANDN,a,b)   # a & ~b
def bit_sort(b, bits):
    """odd-even transposition sort of single bits with AND/OR comparators; returns ascending (min first)."""
    x=list(bits); n=len(x)
    for r in range(n):
        for i in range(r%2, n-1, 2):
            lo=b.AND(x[i],x[i+1]); hi=b.OR(x[i],x[i+1]); x[i],x[i+1]=lo,hi
    return x
def ge_const(b, bits, v, w):
    """[key >= v] for key with bits MSB-first; v in 1..2^w-1"""
    # key>=v: process MSB first: if v_j=1 need bit=1 (or earlier strictly greater)
    # recurrence from LSB: ge = for j from LSB..MSB: ge_j = (v_j? bit&ge_prev : bit|ge_prev), ge_prev init 1
    r=None
    for j in range(w-1,-1,-1):
        vj=(v>>(w-1-j))&1
        if r is None:   # lowest bit, previous ge = 1 (equal-so-far counts as >=)
            r = bits[j] if vj else None   # bit|1 = 1 -> constant true
        else:
            if vj: r=b.AND(bits[j],r)
            else: r=b.OR(bits[j],r) if r is not None else None
        if r is None: r='T'
    return r
def counting_sorter(n,w):
    """thermometer/counting sorter: T[i][v]=[sorted_i>=v] via bit-sorting of G[m][v]=[key_m>=v]; output bit j of sorted_i = XOR over v of T[i][v]*d_{j,v}."""
    V=n*w; b=B(V)
    keys=[[i*w+j for j in range(w)] for i in range(n)]
    T=[{} for _ in range(n)]
    for v in range(1,1<<w):
        G=[]
        for m in range(n):
            # compute ge via explicit loop
            bits=keys[m]; r=None; const=None
            # lowest bit first
            r=None
            for j in range(w-1,-1,-1):
                vj=(v>>(w-1-j))&1
                if j==w-1:
                    r = bits[j] if vj else 'ONE'
                else:
                    if vj: r = b.AND(bits[j],r) if r!='ONE' else bits[j]
                    else: r = b.OR(bits[j],r) if r!='ONE' else 'ONE'
            assert r!='ONE'
            G.append(r)
        S=bit_sort(b,G)   # ascending: S[0]=min bit
        for i in range(n): T[i][v]=S[i]   # sorted_i >= v  iff  #{key>=v} >= n-i  iff S[i]==1 (ascending bit-sort: S[i]=1 iff at least n-i ones)
    outs=[]
    for i in range(n):
        for j in range(w):
            acc=None
            for v in range(1,1<<w):
                d=((v>>(w-1-j))&1)^(((v-1)>>(w-1-j))&1)
                if d: acc=T[i][v] if acc is None else b.XOR(acc,T[i][v])
            outs.append(acc)
    return b.g,outs
def cmp_net_sorter(n,w,net=None):
    """bitwise-lexicographic 2-key comparator (ripple, ~ 7w-4 style) in an odd-even transposition network."""
    V=n*w; b=B(V); keys=[[i*w+j for j in range(w)] for i in range(n)]
    def cmpx(x,y):
        # gt = x>y lexicographic MSB first
        eq_prev=None; gt=None
        for j in range(w):
            e=b.add((1,0,0,1),x[j],y[j])  # xnor
            g=b.GT(x[j],y[j])
            if gt is None: gt=g; eq=e
            else: gt=b.OR(gt,b.AND(eq,g)); eq=b.AND(eq,e)
        lo=[];hi=[]
        for j in range(w):
            d=b.XOR(x[j],y[j]); m=b.AND(d,gt)   # swap mask bit
            lo.append(b.XOR(x[j],m)); hi.append(b.XOR(y[j],m))
        return lo,hi
    for r in range(n):
        for i in range(r%2,n-1,2):
            keys[i],keys[i+1]=cmpx(keys[i],keys[i+1])
    return b.g,[w_ for k in keys for w_ in k]
if __name__=="__main__":
    import sys; sys.path.insert(0,'.'); import pk2_lib as L
    for n,w in ((3,1),(3,2),(4,2),(3,3)):
        for name,f in (('count',counting_sorter),('cmp',cmp_net_sorter)):
            g,o=f(n,w); C=L.Ctx(n,w); T=C.tables(g)
            ok=all(T[x]==C.F[i] for i,x in enumerate(o)) if True else 0
            r=C.eval(g)
            print(n,w,name,'gates',len(g),'exact',ok, 'rl',r[0] if r else None, 'max', max(r[0]) if r else None)

def gadget3(b,x0,x1,x2):
    a01=b.XOR(x0,x1); a02=b.XOR(x0,x2); gg=b.AND(a01,a02); mj=b.XOR(gg,x0); par=b.XOR(a01,x2)
    return b.AND(mj,par), mj, b.OR(mj,par)
def counting_gadget(n,w):
    assert n==3
    V=n*w; b=B(V); keys=[[i*w+j for j in range(w)] for i in range(n)]; T=[{} for _ in range(n)]
    for v in range(1,1<<w):
        G=[]
        for m in range(n):
            bits=keys[m]; r='ONE'
            for j in range(w-1,-1,-1):
                vj=(v>>(w-1-j))&1
                if j==w-1: r = bits[j] if vj else 'ONE'
                else:
                    if vj: r = b.AND(bits[j],r) if r!='ONE' else bits[j]
                    else: r = 'ONE' if r=='ONE' else b.OR(bits[j],r)
            G.append(r)
        S=gadget3(b,*G)
        for i in range(n): T[i][v]=S[i]
    outs=[]
    for i in range(n):
        for j in range(w):
            acc=None
            for v in range(1,1<<w):
                d=((v>>(w-1-j))&1)^(((v-1)>>(w-1-j))&1)
                if d: acc=T[i][v] if acc is None else b.XOR(acc,T[i][v])
            outs.append(acc)
    return b.g,outs

def instantiate(b, prog, outs_idx, inputs):
    """instantiate a w=1 program (operands: >=0 gate, <0 affine mask over its inputs) on wires `inputs`; returns wire ids of gates."""
    ids=[]
    def aff(m):
        sel=[inputs[v] for v in range(len(inputs)) if (m>>v)&1]
        if not sel: return None
        r=sel[0]
        for s in sel[1:]: r=b.XOR(r,s)
        return r
    ZERO=None
    for op,a,c in prog:
        A=ids[a] if a>=0 else aff(-a-1); Bq=ids[c] if c>=0 else aff(-c-1)
        # constants: affine mask 0 -> const 0
        if A is None or Bq is None:
            # fold constant 0 operand: op(0,B) -> unary of B; realise via gate with B,B
            if A is None and Bq is None: ids.append(None); continue
            X=Bq if A is None else A
            if A is None: f=lambda bb:(op[0*2+bb]) ; tt=(op[0],op[1])
            else: tt=(op[0],op[2])
            # tt=(value at X=0, X=1) -> identity/neg/const
            if tt==(0,1): ids.append(X)
            elif tt==(1,0): ids.append(b.add((1,0,1,0),X,X))  # NOT A ; op index f(A,B): (A=0,B=0)->1,(0,1)->0,(1,0)->1,(1,1)->0 = NOT B
            else: ids.append(None)
        else: ids.append(b.add(op,A,Bq))
    return ids
def counting_from(n,w,prog1,outs_idx):
    """counting construction where the bit sorter of the G's is the w=1 program prog1 with sorted outputs at outs_idx (ascending)."""
    V=n*w; b=B(V); keys=[[i*w+j for j in range(w)] for i in range(n)]; T=[{} for _ in range(n)]
    for v in range(1,1<<w):
        G=[]
        for m in range(n):
            bits=keys[m]; r='ONE'
            for j in range(w-1,-1,-1):
                vj=(v>>(w-1-j))&1
                if j==w-1: r = bits[j] if vj else 'ONE'
                elif vj: r = b.AND(bits[j],r) if r!='ONE' else bits[j]
                else: r = 'ONE' if r=='ONE' else b.OR(bits[j],r)
            G.append(r)
        ids=instantiate(b,prog1,outs_idx,G)
        for i in range(n):
            o=outs_idx[i]; T[i][v]=ids[o] if o>=0 else G[-o-1]
    outs=[]
    for i in range(n):
        for j in range(w):
            acc=None
            for v in range(1,1<<w):
                d=((v>>(w-1-j))&1)^(((v-1)>>(w-1-j))&1)
                if d: acc=T[i][v] if acc is None else b.XOR(acc,T[i][v])
            outs.append(acc)
    return b.g,outs
