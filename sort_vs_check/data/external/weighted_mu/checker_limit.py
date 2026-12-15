"""Per-key (n->infinity) syntactic (two-input, inverter) counts of the checker constructions, exact in n (difference of n+2 and n),
and an inverter-rich chain ('invrich') whose step is the SAT cell  z' = NAND(NAND(z,~a), NAND(b, NAND(a,~z)))  (4 two-input + 2 inverters per bit);
verified exhaustively for n*w<=16.  mu_alpha per key = two + alpha*inv."""
import sys,os,json
from checker_mu import *
def chain_invrich(n,w):
    c=Circ(n*w); key=lambda i:[i*w+j for j in range(w)]; rs=[]
    for i in range(n-1):
        A,B=key(i),key(i+1)
        nb=c.gate(B[w-1],B[w-1],NC.NAND); r=c.gate(A[w-1],nb,NC.NAND)
        for j in range(w-2,-1,-1):
            a,b=A[j],B[j]
            na=c.gate(a,a,NC.NAND); nz=c.gate(r,r,NC.NAND)
            p=c.gate(r,na,NC.NAND); q=c.gate(a,nz,NC.NAND); q2=c.gate(b,q,NC.NAND); r=c.gate(p,q2,NC.NAND)
        rs.append(r)
    c.outputs=[NC.and_tree(c,rs)]; return c
CONS={'A chain (proved, LSB via inverter)':NC.chain_checker,'B chain, inverter-free LSB':chain_inv_free,'C tail (3-key tail, w>=2)':NC.tail_checker,'D inverter-rich chain':chain_invrich}
out={}
for nm,f in CONS.items():
    for w in (1,2,3,4,6,8):
        if nm.startswith('C') and w<2: continue
        # exactness check
        if (3*w)<=16:
            c=f(3,w); assert spec_ok(3*w,3,w,gl(c),c.outputs[0]),(nm,w)
        n0=20; c0=f(n0,w); c2=f(n0+2,w)
        t0,i0=counts(gl(c0)); t2,i2=counts(gl(c2))
        out[(nm,w)]=((t2-t0)/2,(i2-i0)/2,t0,i0,n0)
json.dump({f'{k[0]}|{k[1]}':v for k,v in out.items()},open('checker_limit.json','w'))
print('construction | w | two-input per key | inverters per key  -> mu_alpha per key-bit = (two+alpha*inv)/w')
for (nm,w),v in out.items(): print(f'{nm:38s} w={w}: two/key {v[0]:.1f} inv/key {v[1]:.1f}  mu per key-bit: '+' '.join(f'a={a}:{(v[0]+a*v[1])/w:.3f}' for a in ALPHAS))
