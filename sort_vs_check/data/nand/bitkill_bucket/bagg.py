"""Aggregate bucket per-bit kills (out/bcell_*.json) and combine with comparator data (../bitkill/out/cell_*.json)."""
import json, glob, os
HERE=os.path.dirname(os.path.abspath(__file__)); CMP=os.path.join(HERE,'..','bitkill','out')
cmp_min={}
for f in glob.glob(os.path.join(CMP,'cell_*.json')):
    d=json.load(open(f)); n,w=d['n'],d['w']
    for c in d['circuits']:
        m=[min(r['kills'][j] for r in c['keys']) for j in range(w)]
        old=cmp_min.get((n,w))
        cmp_min[(n,w)]=m if old is None else [min(a,b) for a,b in zip(old,m)]
rows=[]; out=[]
bk_min={}
for f in sorted(glob.glob(os.path.join(HERE,'out','bcell_*.json'))):
    d=json.load(open(f)); n,w=d['n'],d['w']; out.append(f'## cell ({n},{w})')
    for side in (0,1):
        best=None
        for nm,c in d['circuits'].items():
            ks=c['keys']; mins=[min(ks[str(k)][f'side{side}']['kills'][j] for k in range(n)) for j in range(w)]
            maxs=[max(ks[str(k)][f'side{side}']['kills'][j] for k in range(n)) for j in range(w)]
            # best single key (max total)
            bk=max(range(n),key=lambda k:sum(ks[str(k)][f'side{side}']['kills']))
            wk=min(range(n),key=lambda k:sum(ks[str(k)][f'side{side}']['kills']))
            out.append(f'- {nm} (NAND {c["nand"]}, B2 {c["b2"]}, {c["verify"]}) side{side}: min over keys {mins} sum {sum(mins)} | max over keys {maxs} | worst key {wk} {ks[str(wk)][f"side{side}"]["kills"]} | best key {bk} {ks[str(bk)][f"side{side}"]["kills"]}')
            best=mins if best is None else [min(a,b) for a,b in zip(best,mins)]
        bk_min[(n,w,side)]=best
    out.append('')
out.append('## per-position min over circuits and keys')
out.append('| cell | side | bucket min profile | sum | comparator min profile | combined min | 5w-1 |'); out.append('|---|---|---|---|---|---|---|')
for (n,w,side),m in sorted(bk_min.items()):
    cm=cmp_min.get((n,w)); comb=[min(a,b) for a,b in zip(m,cm)] if cm else m
    out.append(f'| ({n},{w}) | {side} | {m} | {sum(m)} | {cm if cm else "-"} | {comb} | {5*w-1} |')
open(os.path.join(HERE,'out','bagg_out.txt'),'w').write('\n'.join(out)); print('\n'.join(out))
