import sys,json,glob
sys.path.insert(0,'width')
from nw import tts
def loadw(f):
    L=open(f).read().split('\n'); n,w,g,no=map(int,L[0].split())
    return n,w,[tuple(map(int,L[2+i].split())) for i in range(g)]
def analyze(n,w,gates):
    N=n*w; ins,full=tts(N); val=list(ins)
    for a,b in gates: val.append(full^(val[a]&val[b]))
    atoms={0,full}|set(ins)
    res=[]
    for p in range(N):
        rd=set()
        for gi,(a,b) in enumerate(gates):
            if a==p or b==p:
                f=val[N+gi]
                if f not in atoms: rd.add(f)
        res.append(len(rd))
    M=len({v for v in val[N:] if v not in atoms})
    return M,res
for f in sorted(glob.glob('width/out/*.txt')+glob.glob('width/init/*.txt')):
    try: n,w,g=loadw(f)
    except Exception as e: continue
    if n*w>14: continue
    M,r=analyze(n,w,g)
    cols=[sum(r[i*w+j] for i in range(n)) for j in range(w)]
    print(f.split('/')[-1],n,w,'M',M,'minfan',min(r),'cols',cols,'5(n-1)+1=',5*(n-1)+1,flush=True)
for f in sorted(glob.glob('keystep_adv/best_*.json'))+sorted(glob.glob('keystep_adv/anneal_*.json')):
    d=json.load(open(f)); n,w=d['n'],d['w']
    if n*w>14: continue
    M,r=analyze(n,w,[tuple(g) for g in d['gates']])
    cols=[sum(r[i*w+j] for i in range(n)) for j in range(w)]
    print(f.split('/')[-1],n,w,'M',M,'minfan',min(r),'cols',cols,flush=True)
