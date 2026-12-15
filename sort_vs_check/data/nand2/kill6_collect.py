"""Collect NAND two-key sorters from all sources into kill6_circuits.jsonl (verified, cleaned, unique)."""
import sys, json, glob, os
sys.path.insert(0,'/home/user/fine_grained_crypto/sort_vs_check/data/nand2')
from kill6_lib import *
S='/tmp/claude-0/s/747635350021/scratchpad'
P='/home/user/fine_grained_crypto/sort_vs_check/data/'
found={}   # key -> record
stats={}
def add(c, src, mask=0):
    cc=c.clean()
    if not cc.verify(mask): stats[src+':fail']=stats.get(src+':fail',0)+1; return
    k=(cc.w,mask,cc.key())
    if k in found:
        found[k]['srcs'].append(src); return
    found[k]=dict(cc.to_json(),mask=mask,srcs=[src],size=len(cc.gates))
    stats[src]=stats.get(src,0)+1

def b2(w,gates,outs,src):
    for nm,cv in CONVS.items():
        try: c=from_b2(w,gates,outs,cv)
        except ValueError: stats[src+':const']=stats.get(src+':const',0)+1; return
        if c.clean().verify(): add(c,src); return
    stats[src+':fail']=stats.get(src+':fail',0)+1

def thin(w,gates,src):
    T=spec_out(w)
    for nm,cv in CONVS.items():
        try:
            b=Builder(w); mp=list(range(2*w))
            for (u,x,tt) in gates: mp.append(b.b2(mp[u],mp[x],tt,cv))
        except ValueError: stats[src+':const']=stats.get(src+':const',0)+1; return
        outs=[]
        for t in T:
            if t in b.rep: outs.append(b.rep[t])
        if len(outs)==len(T): add(Circ(w,b.gates,outs),src); return
    stats[src+':noout']=stats.get(src+':noout',0)+1
# k8 SAT results
for l in open(S+'/k8results.jsonl'):
    d=json.loads(l)
    if d['kind']=='sort' and d['n']==2:
        for ci in d['circuits']: add(Circ(d['w'],ci['gates'],ci['outputs']),'k8sat_w%d'%d['w'])
# B2 sources
for e in json.load(open(P+'parts/layerclass_inputs/fams.json')):
    b2(e['w'],e['gates'],e['outputs'],'fams_w%d'%e['w'])
for e in json.load(open(P+'parts/thin_fams275.json')):
    thin(e['w'],e['gates'],'thin_w%d'%e['w'])
for f in ['sorters_2_2','sorters_2_3']:
    for l in open(S+'/%s.jsonl'%f):
        d=json.loads(l); b2(d['w'],d['gates'],d['outputs'],'pop_w%d'%d['w'])
for f in ['ms22','ms23']:
    d=json.load(open(S+'/%s.json'%f)); 
    stats['ms keys '+f]=list(d.keys()) if isinstance(d,dict) else 'list'
    g=d.get('gates'); o=d.get('outputs') or d.get('outs')
    if g: b2(d.get('w',int(f[-1])),g,o,'machine_'+f)
# constructions (ripple 11w-3 etc)
sys.path.insert(0,S)
# SAT outputs
for f in glob.glob(P+'nand2/kill6_sat_*.jsonl'):
    for l in open(f):
        d=json.loads(l); add(Circ(d['w'],d['gates'],d['outs']),'sat_w%d_m%d'%(d['w'],d['mask']),d['mask'])
for l in open(P+'nand2/kill6_constr.jsonl'):
    d=json.loads(l); add(Circ(d['w'],d['gates'],d['outs']),d['srcs'][0])
sys.path.insert(0,S+'/k8')
import constructions as K8
for w in (2,3,4,5):
    c,outs=K8.sorter_net(2,w); add(Circ(w,[tuple(g) for g in c.g],outs),'k8constr_w%d'%w)
base=[r for r in found.values() if r['mask']==0]
# masked variants of everything verified (plain order)
for r in base:
    c=Circ(r['w'],r['gates'],r['outs'])
    if r['w']>3: continue
    for m in range(1,1<<r['w']): add(masked(c,m),'xormask_of_'+r['srcs'][0],m)
with open(P+'nand2/kill6_circuits.jsonl','w') as fo:
    for r in found.values(): fo.write(json.dumps(r)+'\n')
print(stats)
from collections import Counter
C=Counter((r['w'],r['mask']==0) for r in found.values()); print(sorted(C.items())); print(sorted(Counter((r['w'],r['size']) for r in found.values() if r['mask']==0 and r['w']<=3).items()))
