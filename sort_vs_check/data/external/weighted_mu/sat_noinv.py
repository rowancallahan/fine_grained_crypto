"""Is there an INVERTER-FREE (no NAND(y,y)) NAND checker of size s?  usage: sat_noinv.py n w s [timeout]  (prints SAT/UNSAT/TIMEOUT)"""
import sys,os,threading
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(HERE,'..','..','nand'))
import nandsat
from pysat.solvers import Solver
n,w,s=map(int,sys.argv[1:4]); tmo=float(sys.argv[4]) if len(sys.argv)>4 else 200
N,W,S,G,cl=nandsat.build('check',n,w,s)
cl=cl+[[-S[i,j,j]] for i in range(N,W) for j in range(i)]
sol=Solver(name='cadical153',bootstrap_with=cl); res=[None]
th=threading.Thread(target=lambda:res.__setitem__(0,sol.solve()),daemon=True); th.start(); th.join(tmo)
print(n,w,s,'TIMEOUT' if th.is_alive() else ('SAT' if res[0] else 'UNSAT'),flush=True)
