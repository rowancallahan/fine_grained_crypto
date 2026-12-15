"""Chain additivity tests. A gadget g maps (level bits x[0..k-1], state s[0..m-1]) -> new state
(plus optional per-level outputs). Chain of L levels: inputs = L*k level bits then the initial state
(free inputs); outputs = per-level outputs and the final state. Compares C(chain_L) with L*C(g).
usage: chain_test.py NAME Lmax T"""
import sys
from chain_core import mincost
def maj(x,y,z): return (x&y)|(x&z)|(y&z)
GADGETS={
 # name: (k, m, g(x,s) -> (newstate list, outputs list))
 'cmp':   (2,1, lambda x,s: ([maj(1-x[0],x[1],s[0])],[])),
 'fa':    (2,1, lambda x,s: ([maj(x[0],x[1],s[0])],[x[0]^x[1]^s[0]])),
 'pair':  (3,2, lambda x,s: ([maj(1-x[0],x[1],s[0]),maj(1-x[1],x[2],s[1])],[])),
 'xorchain':(1,1, lambda x,s: ([x[0]^s[0]],[])),
 'andchain':(1,1, lambda x,s: ([x[0]&s[0]],[])),
}
def chain(k,m,g,L):
    def F(inp):
        s=inp[L*k:L*k+m]; outs=[]
        for l in range(L):
            s,o=g(inp[l*k:(l+1)*k],s); outs+=o
        return outs+s
    return L*k+m, F
if __name__=='__main__':
    name=sys.argv[1]; Lmax=int(sys.argv[2]); T=float(sys.argv[3])
    k,m,g=GADGETS[name]
    c1=mincost(*chain(k,m,g,1),T=T); res=[c1]
    for L in range(2,Lmax+1): res.append(mincost(*chain(k,m,g,L),T=T))
    print(name,'C(g)=',c1,'chain costs L=1..:',res,'L*C(g):',[L*c1 for L in range(1,Lmax+1)] if isinstance(c1,int) else '')
