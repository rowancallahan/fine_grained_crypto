import sys, json, glob, random, itertools, subprocess, os
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand3')
from lib3 import *
D='/home/user/fine_grained_crypto/sort_vs_check/data/'
R='/home/user/fine_grained_crypto'
random.seed(1)
pool=[]; seen=set()
def add(c,src):
    c=c.clean()
    if not c.verify(): print('BAD',src); return
    k=(c.w,)+c.key()
    if k in seen: return
    seen.add(k); d=c.to_json(); d['src']=src; d['size']=c.size(); pool.append(d)
def addplain(c,src):
    """add raw circuit and plain-converted version"""
    add(c,src+'/raw')
    if c.mask: add(masked(c,c.mask),src+'/plain')

# machine NAND circuits
for f in sorted(glob.glob(D+'nand3/src_machine/circ_sort_3_*.json')):
    d=json.load(open(f)); w=d['w']
    gates=[(g[0],g[1]) for g in d['gates']]
    add(Circ(w,gates,d['outputs']),'machine/'+os.path.basename(f)[9:-5])
# w=1 SAT
for G in (11,12,13):
    try:
        for i,d in enumerate(json.load(open(D+f'nand3/w1_sat_{G}.json'))): add(Circ(1,d['gates'],d['outs']),f'sat1_{G}')
    except FileNotFoundError: pass
# B2 conversions
for w in (1,2,3,4):
    d=json.loads(subprocess.check_output(['git','-C',R,'show',f'origin/lead/machine-motif:sort_vs_check/data/machine/circuits/sort_3_{w}.json']))
    add(from_b2(w,d['gates'],d['outputs']),f'b2conv_sort3_{w}')
for w in (2,3):
    for i,l in enumerate(open(D+f'machine/population/sorters_3_{w}.jsonl')):
        d=json.loads(l)
        try: add(from_b2(w,d['gates'],d['outputs']),f'b2pop_{w}_{i}')
        except Exception as e: pass
# compositions
two={}
for l in open(D+'nand2/kill6_circuits.jsonl'):
    r=json.loads(l); two.setdefault((r['w'],r['mask']),[]).append(r)
def compose(w,m,cs,net):
    N=3*w; gates=[]; 
    wires=list(range(N))  # current wire id for each key bit: key*w+j
    cur=[[i*w+j for j in range(w)] for i in range(3)]
    for (a,b),c2 in zip(net,cs):
        mp=cur[a]+cur[b]
        mp=list(mp)
        for (u,x) in c2['gates']:
            gates.append((min(mp[u],mp[x]),max(mp[u],mp[x]))); mp.append(N+len(gates)-1)
        outs=[mp[o] for o in c2['outs']]
        cur[a]=outs[:w]; cur[b]=outs[w:]
    return Circ(w,gates,[x for k in cur for x in k],m)
nets=[]
for seq in itertools.product([(0,1),(1,2),(0,2)],repeat=3):
    ok=all(True for _ in [0])
    good=True
    for r in range(8):
        v=[(r>>i)&1 for i in range(3)]
        for a,b in seq:
            if v[a]>v[b]: v[a],v[b]=v[b],v[a]
        if v!=sorted(v): good=False;break
    if good: nets.append(seq)
print('networks',len(nets))
for (w,m),lst in sorted(two.items()):
    lst=sorted(lst,key=lambda r:r['size'])
    best=lst[:60] if w<=2 else lst
    for net in nets:
        tries=0
        for t in range(150 if w==2 else 60):
            cs=[random.choice(best) for _ in net] if t>2 else [best[0]]*3
            c=compose(w,m,cs,net)
            if not c.verify(): print('compose fail');break
            addplain(c,f'comp_w{w}_m{m}_{"".join(map(str,[x for p in net for x in p]))}')
print(len(pool))
from collections import Counter
print(sorted(Counter((d['w'],d['mask'],d['size']) for d in pool).items())[:80])
with open(D+'nand3/pool.jsonl','w') as f:
    for d in pool: f.write(json.dumps(d)+'\n')
