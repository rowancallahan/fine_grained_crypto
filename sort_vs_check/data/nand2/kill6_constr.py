"""Hand constructions of NAND 2-key sorters (variants), via function-deduping Builder.  writes kill6_constr.jsonl"""
import sys, json, itertools
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from kill6_lib import *

class B(Builder):
    def AND(s,a,b): return s.inv(s.nand(a,b))
    def OR(s,a,b): return s.nand(s.inv(a),s.inv(b))
    def XOR(s,a,b):
        g=s.nand(a,b); return s.nand(s.nand(a,g),s.nand(b,g))
    def XNOR(s,a,b): return s.inv(s.XOR(a,b))
    def MUX(s,c,a,b):  # c?a:b
        return s.nand(s.nand(c,a),s.nand(s.inv(c),b))
    def MAJ(s,a,b,c): return s.OR(s.AND(a,b),s.AND(c,s.OR(a,b)))

def le_lsb(b,A,Bk,mode):
    """wire = [A <= B], A,B MSB-first lists"""
    w=len(A); z=None
    for j in range(w-1,-1,-1):
        a,bb=A[j],Bk[j]
        if z is None: z=b.OR(b.inv(a),bb)
        elif mode=='maj': z=b.MAJ(b.inv(a),bb,z)
        else: z=b.MUX(b.XOR(a,bb),bb,z)     # differ -> b_j else carry
    return z

def le_msb(b,A,Bk,mode):
    w=len(A); L=None; E=None
    for j in range(w):
        a,bb=A[j],Bk[j]
        lt=b.AND(b.inv(a),bb); eq=b.XNOR(a,bb) if mode=='xnor' else b.inv(b.XOR(a,bb))
        if L is None: L,E=lt,eq
        else: L=b.OR(L,b.AND(E,lt)); E=b.AND(E,eq)
    return b.OR(L,E)

def build(w,cmp_kind,swap_kind):
    b=B(w); A=list(range(w)); Bk=list(range(w,2*w))
    if cmp_kind=='lsb_maj': s=le_lsb(b,A,Bk,'maj')
    elif cmp_kind=='lsb_mux': s=le_lsb(b,A,Bk,'mux')
    elif cmp_kind=='msb_xnor': s=le_msb(b,A,Bk,'xnor')
    else: s=le_msb(b,A,Bk,'xor')
    mn=[];mx=[]
    for j in range(w):
        a,bb=A[j],Bk[j]
        if swap_kind=='mux': mn.append(b.MUX(s,a,bb)); mx.append(b.MUX(s,bb,a))
        elif swap_kind=='xor':
            d=b.XOR(a,bb); t=b.AND(d,s)     # s=1: a is min -> max=b: max = a xor (d and s)?? max = s? b : a = a xor (d&s)
            mx.append(b.XOR(a,t)); mn.append(b.XOR(bb,t))
        elif swap_kind=='andor' and j==0: mn.append(b.AND(a,bb)); mx.append(b.OR(a,bb))
        elif swap_kind=='andor': mn.append(b.MUX(s,a,bb)); mx.append(b.MUX(s,bb,a))
        else: raise
    return Circ(w,b.gates,mn+mx)

if __name__=='__main__':
    out=[]
    for w in (2,3,4):
        for ck in ('lsb_maj','lsb_mux','msb_xnor','msb_xor'):
            for sk in ('mux','xor','andor'):
                c=build(w,ck,sk).clean()
                ok=c.verify()
                print(w,ck,sk,len(c.gates),ok)
                if ok: out.append(dict(c.to_json(),mask=0,srcs=['constr_%s_%s'%(ck,sk)],size=len(c.gates)))
    with open('kill6_constr.jsonl','w') as f:
        for r in out: f.write(json.dumps(r)+'\n')
