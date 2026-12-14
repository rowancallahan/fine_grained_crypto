import json, math, sys
import tricks as T
R = json.load(open('tricks.json'))
def get(k): 
    r = R.get(k); return r['size'] if r and 'size' in r else None
names = ['net','count1','radix_lsd','radix_msb','bucket','rank_route']
print('skipped:', sorted(k for k,v in R.items() if 'skipped' in v))
print('verified modes:', {m: sum(1 for v in R.values() if v.get('verified')==m) for m in ('exhaustive','random')})
for w in T.WS:
    print(f'\n## w={w}'); print('n | netBatch | netKnownFormula | LB(4w-1)ceil | checker | ' + ' | '.join(names[1:]) + ' | best trick/netKnown')
    for n in T.NS:
        net = get(f'net/{n}/{w}'); kf = T.BEST_KNOWN[n]*T.cmpx_cost(w)
        vals = [get(f'{x}/{n}/{w}') for x in names[1:]]
        bt = [(v,x) for v,x in zip(vals,names[1:]) if v]
        b = min(bt) if bt else None
        print(n,'|',net,'|',kf,'|',T.lb_cost(n,w),'|',T.checker_cost(n,w),'|',' | '.join(str(v) for v in vals),'|', (b[1], round(b[0]/kf,2)) if b else None)
