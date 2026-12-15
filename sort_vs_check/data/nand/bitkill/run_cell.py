"""usage: run_cell.py n w [MM]   -> bitkill/out/cell_n_w.json (all circuits, all keys, per-position kills + categories)"""
import sys, time, json
from bklib import *
n,w=int(sys.argv[1]),int(sys.argv[2])
MM=sys.argv[3] if len(sys.argv)>3 else '/tmp/claude-0/s/778134310358/scratchpad/mm/sort_vs_check/data/machine/nand/'
t0=time.time()
if (n,w)==(8,3):
    circs=[('net_opt19',net_circuit(8,3,NET8_OPT)),('net_oem19',net_circuit(8,3,oem(8))),('net_bitonic24',net_circuit(8,3,bitonic(8)))]
    if len(sys.argv)>4: circs=[x for x in circs if x[0] in sys.argv[4].split(',')]
else:
    circs=load_cell(n,w,MM)
    import constructions as K
    circs.append(('net_std',net_circuit(n,w,K.NETS[n])))
    ins=[(i,j) for j in range(1,n) for i in range(j-1,-1,-1)]   # insertion network (comparators (i,i+1) chains)
    ins=[(i,i+1) for j in range(1,n) for i in range(j-1,-1,-1)]
    bub=[(i,i+1) for r in range(n-1) for i in range(n-1-r)]
    for nm,net in (('net_ins',ins),('net_bubble',bub),('net_oem',oem(n)),('net_bitonic',bitonic(n))):
        if all(max(p)<n for p in net) and check_net(n,net): circs.append((nm,net_circuit(n,w,net)))
res=[]
for name,c in circs:
    t=time.time()
    if c.N<=16: ok=sorts_exh(c); how='exhaustive'
    else: ok=sorts_random(c); how='random40000+ties'
    if not ok: print('NOSORT',name); continue
    rows=[]
    for k in range(n):
        Ms,steps=analyze(c,k)
        rows.append(dict(key=k,Ms=Ms,kills=[s[0] for s in steps],cats=[s[1] for s in steps]))
    res.append(dict(name=name,gates=len(c.gates),verify=how,keys=rows))
    print(name,len(c.gates),how,'min kills per j over keys:',[min(r['kills'][j] for r in rows) for j in range(w)],'%.1fs'%(time.time()-t),flush=True)
json.dump(dict(n=n,w=w,circuits=res),open(f'out/cell_{n}_{w}'+('_'+sys.argv[4].replace(',','+') if len(sys.argv)>4 else '')+'.json','w'))
print('total %.1fs'%(time.time()-t0))
