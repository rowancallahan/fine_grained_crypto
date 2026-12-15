"""Random comparator networks -> NAND threshold sorters (n inputs). Per input x:=0: atom deaths, NF drop.
Report min over circuits of max over x, and of min over x."""
import sys,random,itertools,collections,json
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from kill6_lib import ntt,var_tt
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import cof
n=int(sys.argv[1]); T=int(sys.argv[2]); random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 1)
N=n; full=ntt(N)
def build(net, style):
    f=[var_tt(N,i) for i in range(N)]; rep={x:i for i,x in enumerate(f)}; gates=[]
    def nand(a,b):
        h=full&~(f[a]&f[b])
        if h in rep: return rep[h]
        f.append(h); gates.append((a,b)); rep[h]=len(f)-1; return len(f)-1
    w=list(range(N))
    for (i,j) in net:
        a,b=w[i],w[j]
        g=nand(a,b); lo=nand(g,g)
        if style==0: hi=nand(nand(a,a),nand(b,b))
        else: hi=nand(nand(a,g),nand(b,g)) if False else nand(nand(a,a),nand(b,b))
        w[i],w[j]=lo,hi
    return f,gates,w
def sorts(net):
    for r in range(1<<n):
        v=[(r>>i)&1 for i in range(n)]
        for i,j in net:
            if v[i]>v[j]: v[i],v[j]=v[j],v[i]
        if any(v[k]>v[k+1] for k in range(n-1)): return False
    return True
def analyze(f,outs):
    # keep only gates needed for outputs
    G=range(N,len(f)); at0={0,full}|{var_tt(N,t) for t in range(N)}
    res=[]
    for x in range(N):
        at1=at0-{var_tt(N,x)}; nxt=[cof(h,x,0,N) for h in f]
        dead=len({f[g] for g in G if f[g] not in at0 and nxt[g] in at1})
        drop=len({f[g] for g in G if f[g] not in at0})-len({nxt[g] for g in G if nxt[g] not in at1})
        res.append((dead,drop))
    return res
seen=set(); MX=collections.Counter(); MN=collections.Counter(); sizes=collections.Counter()
for t in range(T):
    net=[]
    while not sorts(net):
        i,j=sorted(random.sample(range(n),2)); net.append((i,j))
    # prune redundant comparators
    k=0
    while k<len(net):
        if sorts(net[:k]+net[k+1:]): net=net[:k]+net[k+1:]
        else: k+=1
    f,gates,outs=build(net,0)
    key=tuple(sorted(f[N:]))
    if key in seen: continue
    seen.add(key)
    r=analyze(f,outs); sizes[len(gates)]+=1
    MX[max(r)]+=1; MN[min(r)]+=1
print('n',n,'distinct',len(seen),'sizes',sorted(sizes.items()))
print(' max over x (deaths,drop):',sorted(MX.items())[:5])
print(' min over x (deaths,drop):',sorted(MN.items())[:5])
