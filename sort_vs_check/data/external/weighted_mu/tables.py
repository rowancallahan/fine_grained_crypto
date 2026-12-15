"""T5.3 table: alpha vs (sorter provable forced drop per key-bit c_alpha=1+2alpha, measured pool minima, best checker mu per key-bit, separation?)."""
import json
from wmu import ALPHAS
L=json.load(open('checker_limit.json')); rows=json.load(open('sorter_drop.json'))
ws=(1,2,3,4,8)
def best(a,w):
    c=[((v[0]+a*v[1])/w,k.split('|')[0][:1]) for k,v in L.items() if int(k.split('|')[1])==w]
    return min(c)
print('alpha | provable c=1+2a | pool min per-bit total drop (any key) | pool min per-key-bit (sum/w) | best checker per key-bit (n->inf): '+' '.join(f'w={w}' for w in ws)+' w->inf (5-... see md) | provable sep?')
for a in ALPHAS:
    tot=min(r[f'tot{a}'] for r in rows)
    ks={}
    for r in rows: ks[(r['cell'],r['circ'],r['key'])]=ks.get((r['cell'],r['circ'],r['key']),0)+r[f'tot{a}']
    perkb=min(v/int(k[0].split('_')[1]) for k,v in ks.items())
    ch=[best(a,w) for w in ws]
    c=1+2*a
    print(f'{a:<4} | {c:.2f} | {tot:.2f} | {perkb:.2f} | '+' '.join(f'{x[0]:.2f}({x[1]})' for x in ch)+' | '+('yes' if any(c>x[0] for x in ch) else 'no'))
# large-w limit of best checker per key-bit: min(5-(0 terms), D: 4+2a) -> compute at w=1000 from per-key formulas
for a in ALPHAS:
    w=1000; A=(5*w-3+2*a)/w; B=(5*w-2+a)/w; D=(4*w-2+2*a*w)/w
    print('w->inf (w=1000) a=',a,'A %.3f B %.3f D %.3f min %.3f'%(A,B,D,min(A,B,D)))
