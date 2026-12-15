import json, math
d=json.load(open('out_part1.json'))
cells={}
for nm,v in d.items(): cells.setdefault(nm.split('/')[0],[]).append((nm,v))
fields=['cut','deaths','cut_minus_deaths','cut_minus_deathsMerge','cut_minus_w3','cut_minus_wD','cut_minus_readers','cutB','cutB_minus_deaths','cutB_minus_deathsMerge','cutB_minus_wD','cutB_minus_w3','cutB_minus_readers','U','U_nonatom','U_nonatom_funcs','a2','a2_minus_deaths','a2_minus_deathsMerge','a2_minus_wD','w3','Rk']
print('| cell | #circ | #(circ,key) | metric | min | median | max | argmin |')
print('|---|---|---|---|---|---|---|---|')
for cell,L in cells.items():
    inst=[(nm,r) for nm,v in L for r in v['keys']]
    for f in fields:
        vals=sorted(r[f] for _,r in inst); arg=min(inst,key=lambda t:t[1][f])
        print(f"| {cell} | {len(L)} | {len(inst)} | {f} | {vals[0]} | {vals[len(vals)//2]} | {vals[-1]} | {arg[0].split('/')[1]} k{arg[1]['key']} |")
    ok=sum(1 for _,r in inst if r['cutB_minus_deaths']>=math.ceil(r['half_log2R']))
    z=sum(1 for _,r in inst if r['cut_minus_deaths']==0); zm=sum(1 for _,r in inst if r['cut_minus_deathsMerge']==0)
    zb=sum(1 for _,r in inst if r['cutB_minus_deaths']==0)
    print(f"| {cell} | | {len(inst)} | #(cut\\deaths==0) / #(cut\\deathsMerge==0) / #(cutB\\deaths==0) / #(cutB\\deaths >= ceil(log2R/2)) | {z} / {zm} / {zb} / {ok} | | | |")
