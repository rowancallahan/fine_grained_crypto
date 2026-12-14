import sys,json,time
import satenum as SE
n,w,s,extra=map(int,sys.argv[1:5])
c,dt=SE.solve_min('sortcheck',n,w,s,extra=extra)
print(json.dumps(dict(kind='sort+check',n=n,w=w,s=s,extra=extra,result='SAT' if c else 'UNSAT',time=round(dt,1),gates=c['gates'] if c else None,outputs=c['outputs'] if c else None)),flush=True)
