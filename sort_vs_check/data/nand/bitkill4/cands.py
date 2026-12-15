import sys; sys.path.insert(0,'/tmp/claude-0/s/778134310358/scratchpad')
from an4 import *
n,w=int(sys.argv[1]),int(sys.argv[2])
rs=run(n,w)
tot=collections.Counter(); fails=collections.defaultdict(list)
for r in rs:
    c=r['circ']; N=c.N; img=r['img']; k,j=r['k'],r['j']; xt=k*w+j
    cl=r['cl']; dead=r['dead']; groups=r['groups']
    inv={}   # class -> merge group size
    for g,fs in groups.items():
        for f in fs: inv[f]=len(fs)
    R=set(r['R']); f0=r['f0']
    def status(f):  # f is a class key (function) or None
        if f is None or f not in cl: return None
        if f in dead: return 'R' if f in R else 'ZL'
        if inv.get(f,1)>1: return 'M'
        return None
    def ok_death_or_merge(f):
        s=status(f)
        if s is None or f==f0: return False
        if s=='R': return len(R)>=3
        return True
    # candidate sets of classes
    outs=lambda o:c.outputs[o*w+j]
    def gate_in(wire): 
        return [img[y] for y in c.gates[wire-N]] if wire>=N else []
    cand={}
    o1=outs(1)
    cand['a_rank1_out_inputs']=any(ok_death_or_merge(f) for f in gate_in(o1))
    cand['e_rank1_out_itself']=ok_death_or_merge(img[o1])
    cand['rank1_out_or_inputs']=cand['a_rank1_out_inputs'] or cand['e_rank1_out_itself']
    on=outs(n-1)
    cand['d_max_out_or_inputs']=ok_death_or_merge(img[on]) or any(ok_death_or_merge(f) for f in gate_in(on))
    rd=set(img[g+N] for g,(a,b) in enumerate(c.gates) if (g+N) in c.live() and xt in (a,b) and img[g+N] in cl)
    cand['b_reader_dead_>=3']=len([f for f in rd if f in R])>=3 
    cand['b_reader_dead_beyond_c']=len([f for f in rd if f in R])>=3 or (len(R)>=3 and len(rd&R)>=1)
    cons=set()
    for f in R:
        for y in cl[f]:
            for g,(a,b) in enumerate(c.gates):
                if (g+N) in c.live() and y in (a,b): cons.add(img[g+N])
    cand['c_consumer_of_dead_merges']=any(status(f)=='M' for f in cons)
    cand['c_consumer_of_dead_dies_or_merges']=any(status(f) in('M','ZL') and f!=f0 for f in cons)
    cand['any_merge']=r['merge']>0
    cand['R>=3']=len(R)>=3
    cand['Z\\f0 or L nonempty']=len(r['Z'])>1 or len(r['L'])>0
    cand['R>=3 or Z\\f0 or L or merge']=len(R)>=3 or len(r['Z'])>1 or len(r['L'])>0 or r['merge']>0
    for kk,v in cand.items():
        tot[kk]+=1
        if not v: fails[kk].append((r['c'],k,j))
print(n,w,len(rs))
for kk in tot: print('  %-40s fail %d/%d'%(kk,len(fails[kk]),tot[kk]), fails[kk][:2])
