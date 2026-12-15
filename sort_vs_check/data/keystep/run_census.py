import sys, json, glob, os
sys.path.insert(0, '../keyfix'); sys.path.insert(0, '.')
import census, verify_sl
D = '..'
CELLS = {(2,2),(2,3),(3,2),(3,3),(4,2)}
files = []
for pat in ['keyfix/*.json','layermenu/*.json','machine/circuits/sort_*.json','cell33/*.json','cell33/circuits/*.json','doubling/*.json','twokey/*.json','keystep/adv_compose*.json','keystep/sa_*_[bc].json']:
    files += glob.glob(os.path.join(D, pat))
# a few thin_new hunt families (representatives)
files += sorted(glob.glob(os.path.join(D,'cell33/thin_new/*.json')))[::12]
out = []
for f in sorted(files):
    try: c = json.load(open(f))
    except Exception: continue
    if not (isinstance(c, dict) and 'gates' in c and (c['n'], c['w']) in CELLS): continue
    c = census.norm(c)
    R = verify_sl.checks(c)
    A = census.analyse(c); rs = census.row(A); w = A['w']
    kills = {f"{k}:{cv}": len(D_) for (k, cv), D_ in A['res'].items()}
    out.append(dict(file=os.path.relpath(f, D), n=A['n'], w=w, N=A['N'], exact=R['exact'], valid=R['valid'], kills=kills,
                    maxkill=max(kills.values()), minkill=min(kills.values()),
                    minunion=min(r['union'] for r in rs), maxinter=max(r['inter'] for r in rs), rows=rs))
    print(out[-1]['file'], (A['n'], w), 'N', A['N'], 'exact', R['exact'], 'maxkill', out[-1]['maxkill'], 'minunion', out[-1]['minunion'], flush=True)
json.dump(out, open('census.json', 'w'), indent=1)
