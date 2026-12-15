"""XOR-mask ThinMasked instances: in S3 = S|top_i:=0|t:=0, list the t'-dependent classes collapsing under t':=0
(trivial image, or image equal to another class), and describe them: pure reader of t'?  sorter output (rank,bit)?"""
import sys, ast, collections
import numpy as np
import thinmask as tm
seen=set(); stats=collections.Counter(); n=0
for line in open('thinmask.out'):
    if not line.startswith('INSTANCE') or "'shapes': ['xor']" not in line: continue
    d=ast.literal_eval(line[len('INSTANCE '):line.rindex('}')+1])
    key=(d['file'],d['ver'],d['i'],d['t'])
    if key in seen: continue
    seen.add(key)
    path=tm.os.path.join(tm.HERE,'..',d['file'])
    c,cols,ok=tm.families(path); V=c['n']*c['w']; wp=c['w']; ctx=tm.Ctx(V)
    G=[np.array(t,np.uint8) for t in cols[V:]]
    if d['ver']=='c1': G=[(1-g[::-1]) for g in G]
    outs=c['outputs']
    ti=d['i']*wp; t=d['t']; tops=[i*wp for i in range(3)]; tq=[x for x in tops if x not in (ti,t)][0]
    def r(f): return f[ctx.sub(ti,0)][ctx.sub(t,0)]
    S3={}
    for k,g in enumerate(G): S3.setdefault(r(g).tobytes(),(r(g),k))
    outmap={}
    for o_i,o in enumerate(outs):
        if o>=V: outmap.setdefault(r(G[o-V] if d['ver']=='c0' else G[o-V]).tobytes(),[]).append(o_i)
    cls={}
    for b,(f,k) in S3.items():
        if not ctx.isTriv(f): cls.setdefault(ctx.nm(f),(f,k))
    imgs=collections.defaultdict(list)
    for kk,(f,k) in cls.items():
        im=f[ctx.sub(tq,0)]; imgs[None if ctx.isTriv(im) else ctx.nm(im)].append(kk)
    desc=[]
    for kk,(f,k) in cls.items():
        if not ctx.dep(f,tq): continue
        im=f[ctx.sub(tq,0)]; key_=None if ctx.isTriv(im) else ctx.nm(im)
        if key_ is not None and len(imgs[key_])<2: continue
        # pure reader: f = op(tq, h) with h indep of tq  <=> f restricted to tq=0 and tq=1 are both functions of a common h... test: f|0 and f|1 each in {const, h, ~h} with h = some fixed function
        f0=f[ctx.sub(tq,0)]; f1=f[ctx.sub(tq,1)]
        pure = (f0==f1).all() or (f0==1-f1).all() or len(set(map(bytes,[f0.tobytes(),f1.tobytes()])))<=2 and (ctx.isTriv(f0) or ctx.isTriv(f1))
        isout=[o for o in outmap.get(f.tobytes(),[])]+[o for o in outmap.get((1-f).tobytes(),[])]
        desc.append(('triv' if key_ is None else 'merge', 'pure' if pure else 'deep', 'out%s'%isout if isout else 'gate'))
    stats[tuple(sorted(desc))]+=1; n+=1
    if n<=6: print(d['file'],d['ver'],'i',d['i'],'t',t,'->',sorted(desc))
print('instances',n)
for k,v in stats.most_common(12): print(v,k)
