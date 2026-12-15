import sys,time,json,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from nand_checker import *
import nand_tools as NT
from circ import verify
n,w,sec,rounds=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
c=tail_checker(n,w); verify(c,'check',n,w); best=NT.nand_cleanup(c); verify(best,'check',n,w)
print('start',c.size,best.size,flush=True)
for sd in range(rounds):
    b,f,_=NT.anneal(best,'check',n,w,lambda x:x.size,best.size+1,time.time()+sec,seed=sd,K=9,maxin=7,timeout=10)
    verify(b,'check',n,w); print('round',sd,b.size,flush=True)
    if b.size<best.size:
        best=b; json.dump({'n':n,'w':w,'size':b.size,**gate_list(b)},open(f'nand/checker_anneal_{n}_{w}.json','w'))
print('final',best.size)
