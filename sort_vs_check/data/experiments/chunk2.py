import sys, itertools, json
from synth import synth
k=int(sys.argv[1]); tl=int(sys.argv[2])
def f(c,a1,b1,a0,b0,s):
    A=2*a1+a0; B=2*b1+b0
    cn = c if A==B else int(A>B)
    mn,mx=(B,A) if s else (A,B)
    return (cn, mn>>1, mn&1, mx>>1, mx&1)
rows=[(x,f(*x)) for x in itertools.product((0,1),repeat=6)]
r=synth(6,rows,k,tlim=tl,notdep=(0,5))
print(k,r,flush=True)
