"""Weighted measure mu_alpha on NAND families / circuits.  Python ints as truth tables.
Wire p<N is input p (key i = p//w, bit j = p%w, j=0 MSB); wire N+g is gate g = NAND(a,b).

FAMILY mu_alpha(S) for S = set of functions of the gate wires (deduplicated):
   * members that are constant or a positive literal are free ("atoms", as in Lean `M`)
   * a negated literal member ~x_p costs alpha          (it is the inverter NAND(x_p,x_p))
   * the other members are grouped in complement classes {f,~f}; a class costs 1 if only one of f,~f is a member
     and 1+alpha if both are (one is NAND(u,v), the later one is the inverter NAND(f,f)).
   alpha=1 gives Lean's M(S); alpha=0 gives the class count N(S) (negated literals free).
   mu_alpha(S) <= syntactic mu_alpha(C) = #(gates with distinct inputs) + alpha*#(NAND(y,y)) <= size  (see md).
"""
def tts(N,gates):
    rows=1<<N; M=(1<<rows)-1; V=[]
    for p in range(N):
        v=((1<<(1<<p))-1)<<(1<<p); L=1<<(p+1)
        while L<rows: v|=v<<L; L*=2
        V.append(v)
    t=list(V)
    for g in gates: t.append(M&~(t[g[0]]&t[g[1]]))
    return M,V,t

class Fam:
    """function-level analysis helper for one circuit"""
    def __init__(s,N,gates,outputs=None):
        s.N=N; s.gates=[list(g[:2]) for g in gates]; s.outputs=outputs
        s.M,s.V,s.tt=tts(N,s.gates)
        s.nV=[s.M&~v for v in s.V]
        s.neg=set(s.nV); s.pos=set(s.V)
    def rs(s,f,p,c):
        sh=1<<p
        if c==0: g=f&s.nV[p]; return g|(g<<sh)
        g=f&s.V[p]; return g|(g>>sh)
    def restr(s,f,R):
        for p,c in R: f=s.rs(f,p,c)
        return f
    def members(s,R=(),wires=None):
        """set of distinct non-atom functions of gate wires (restricted by R)"""
        S=set()
        for x in (wires if wires is not None else range(s.N,s.N+len(s.gates))):
            f=s.restr(s.tt[x],R)
            if f==0 or f==s.M or f in s.pos: continue
            S.add(f)
        return S
    def mu(s,S,alpha):
        """returns (mu_alpha, nonlit classes, 2-member classes, neglits)"""
        M=s.M; cls={}; nl=0
        for f in S:
            if f in s.neg: nl+=1; continue
            cls.setdefault(min(f,M&~f),[]).append(f)
        k=len(cls); two=sum(len(v)==2 for v in cls.values())
        return k+alpha*(two+nl),k,two,nl
    def mu_syntactic(s,alpha,live=None):
        two=inv=0
        for a,b in s.gates:
            if a==b: inv+=1
            else: two+=1
        return two+alpha*inv,two,inv

ALPHAS=[0,0.25,0.5,0.75,1]
