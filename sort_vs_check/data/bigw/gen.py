"""Parametric 3-key NAND sorters for any w (inputs: key i bit j = var i*w+j, bit 0 = MSB).
Styles: composition of three 2-key sorters by a comparator network, or direct rank-select."""
import itertools
class C:
    def __init__(s,N): s.N=N; s.g=[]; s.h={}
    def nand(s,a,b):
        k=(min(a,b),max(a,b))
        if k in s.h: return s.h[k]
        s.g.append(k); s.h[k]=s.N+len(s.g)-1; return s.h[k]
    def inv(s,a): return s.nand(a,a)
    def and_(s,a,b): return s.inv(s.nand(a,b))
    def or_(s,a,b): return s.nand(s.inv(a),s.inv(b))
    def mux(s,sel,p,q,nsel=None):  # sel ? q : p
        ns=s.inv(sel) if nsel is None else nsel
        return s.nand(s.nand(sel,q),s.nand(ns,p))
def lt_borrow(c,a,b,w,var):
    """[a<b] via LSB-first borrow chain; var picks maj implementation"""
    br=None
    for j in reversed(range(w)):
        na=c.inv(a[j])
        if br is None: br=c.and_(na,b[j]); continue
        if var==0:   # maj = or(and(na,b), and(br, or(na,b)))
            br=c.or_(c.and_(na,b[j]),c.and_(br,c.or_(na,b[j])))
        else:        # maj via nands: NAND(NAND(na,b), NAND(br, NAND(NAND(na,na)?..)))
            t1=c.nand(na,b[j]); t2=c.nand(c.inv(t1) if False else c.nand(t1,t1),c.inv(c.inv(br)))
            x=c.nand(na,br); y=c.nand(b[j],br)
            br=c.inv(c.and_(c.and_(t1,x),y))  # maj = not( nand(na,b) & nand(na,br) & nand(b,br) )
    return br
def lt_msb(c,a,b,w):
    """[a<b] MSB-first: eq-prefix and lt accumulators"""
    lt=None; eq=None
    for j in range(w):
        na=c.inv(a[j]); l=c.and_(na,b[j]); g=c.and_(a[j],c.inv(b[j]))
        e=c.nand(c.nand(a[j],b[j]),c.nand(na,c.inv(b[j])))  # xnor
        if lt is None: lt=l; eq=e; continue
        lt=c.or_(lt,c.and_(eq,l)); eq=c.and_(eq,e)
    return lt
def sort2(c,a,b,w,style):
    lt=lt_borrow(c,a,b,w,style%2) if style<2 else lt_msb(c,a,b,w)
    nl=c.inv(lt)
    lo=[c.mux(lt,b[j],a[j],nl) for j in range(w)]
    hi=[c.mux(lt,a[j],b[j],nl) for j in range(w)]
    return lo,hi
NETS=[seq for seq in itertools.product([(0,1),(1,2),(0,2)],repeat=3)
      if all((lambda v:[v.__setitem__(slice(a,b+1,b-a),sorted([v[a],v[b]])) for a,b in seq] and v==sorted(v))([(r>>i)&1 for i in range(3)]) for r in range(8))]
def build_comp(w,net,styles):
    c=C(3*w); keys=[[i*w+j for j in range(w)] for i in range(3)]
    for (a,b),st in zip(net,styles):
        keys[a],keys[b]=sort2(c,keys[a],keys[b],w,st)
    return c,[x for k in keys for x in k]
def build_rank(w,style):
    """direct: lt01,lt02,lt12 then each output = mux tree on comparisons"""
    c=C(3*w); K=[[i*w+j for j in range(w)] for i in range(3)]
    l01=lt_borrow(c,K[0],K[1],w,style); l02=lt_borrow(c,K[0],K[2],w,style); l12=lt_borrow(c,K[1],K[2],w,style)
    m01=[c.mux(l01,K[1][j],K[0][j]) for j in range(w)]      # min(k0,k1)
    M01=[c.mux(l01,K[0][j],K[1][j]) for j in range(w)]      # max(k0,k1)
    # min of all: if l02&l01 -> k0 ; elif l12 & not l01 -> k1 ; else k2
    mn_sel=c.mux(l01,l12,l02)            # [min(k0,k1) < k2]
    mn=[c.mux(mn_sel,K[2][j],m01[j]) for j in range(w)]
    mx_sel=c.mux(l01,l02,l12)            # [max(k0,k1) < k2]
    mx=[c.mux(mx_sel,M01[j],K[2][j]) for j in range(w)]
    # mid: if k2 < min01 -> min01; elif k2 > max01 (mx_sel) -> max01; else k2
    lo_sel=c.inv(mn_sel)                 # k2 <= min01
    mid=[c.mux(mx_sel,c.mux(lo_sel,K[2][j],m01[j]),M01[j]) for j in range(w)]
    return c,mn+mid+mx
def all_circuits(w):
    out=[]
    for net in NETS:
        for st in itertools.product(range(3),repeat=3):
            out.append(('comp%s%s'%(''.join(f'{a}{b}' for a,b in net),''.join(map(str,st))),)+build_comp(w,net,st))
    for st in (0,1): out.append(('rank%d'%st,)+build_rank(w,st))
    return out
