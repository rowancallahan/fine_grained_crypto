import sys, random, time, itertools, enc, cubes
from pysat.solvers import Solver
kind,n,w,s,k,seed,solver=sys.argv[1],*map(int,sys.argv[2:6]),int(sys.argv[6]),sys.argv[7]
B=enc.build(kind,n,w,s,2)
random.seed(seed)
allc=list(itertools.islice(cubes.gen_prefixes(B['N'],k),None)) if k<=3 else None
c=random.choice(allc)
t=time.time();sv=Solver(name=solver,bootstrap_with=B['cl']);r=sv.solve(assumptions=cubes.lits(B,c));print(seed,c,r,round(time.time()-t,1),flush=True)
