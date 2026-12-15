"""Min-NAND cells for the ripple step maj(~a,b,z) with chosen z/out polarity (inputs a,b,z; 3 inputs)."""
import itertools, json
import nandsat as ns
def custom(f, N, s):
    # reuse build() by monkeypatching targets
    old = ns.targets
    ns.targets = lambda kind,n,w: [[f(x) for x in range(1<<N)]]
    try:
        Nn, W, S, G, cl = ns.build('x',N,1,s)
        from pysat.solvers import Solver
        sol = Solver(name='cadical153', bootstrap_with=cl)
        if not sol.solve(): return None
        m = set(l for l in sol.get_model() if l>0)
        return ns.decode(m,Nn,W,S,G,1)
    finally: ns.targets = old
def bit(x,i): return (x>>i)&1
for zpol in (0,1):
    for opol in (0,1):
        def f(x):
            a,b,z = bit(x,0),bit(x,1),bit(x,2)^zpol
            return (((1-a)&b)|(((1-a)|b)&z)) ^ opol
        for s in range(1,9):
            r = custom(f,3,s)
            if r: print('zpol',zpol,'opol',opol,'size',s,r); break
