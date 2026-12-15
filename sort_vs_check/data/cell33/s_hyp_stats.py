"""Test the proposed extra hypothesis (S): for all tops i' and constants c, NOT (N(S|top_i':=c) + 4 <= N S)  [all single-top kills <= 3]
on (1) the known isolated examples, (2) every instance stored in thinmask.out (parsed), recomputing the full kill table per file.
usage: python3 s_hyp_stats.py"""
import os, sys, ast, json, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import numpy as np, thinmask as tm, kf

def kills(path):
    c = tm.load(path); V = c['n'] * c['w']; ctx = tm.Ctx(V)
    cols = kf.evaluate(c); G = list({np.array(t, np.uint8).tobytes(): np.array(t, np.uint8) for t in cols[V:]}.values())
    N0 = tm.Ncls(ctx, G); r = {}
    for i in range(3):
        for cc in (0, 1): r[(i, cc)] = N0 - tm.Ncls(ctx, tm.image(ctx, G, [(i * c['w'], cc)]))
    
    try: ok = kf.sort_ok(c, cols)
    except Exception: ok = None      # circuit has no complete output list (not a sorter record)
    return N0, r, ok

print('== known isolated examples ==')
for f in ['isolated_example_and.json', 'isolated_example_xor.json', 'h4_iso.json', 'h4_iso_xor.json', 'h3_lift_3_3_1_i0.json']:
    N0, r, ok = kills(os.path.join(HERE, f)); mx = max(r.values())
    print(f'{f}: sorts={ok} N(S)={N0} kills(i,c)={r}  max={mx}  satisfies S: {mx <= 3}')
print('== thinmask.out instances ==')
inst = []
for line in open(os.path.join(HERE, 'thinmask.out')):
    if line.startswith('INSTANCE '):
        d = ast.literal_eval(line[len('INSTANCE '):line.rindex('}') + 1]); d['sorter'] = line.strip().endswith(' sorter'); inst.append(d)
print('instances', len(inst), 'files', len({d['file'] for d in inst}))
tab = {}
for f in sorted({d['file'] for d in inst}):
    try: tab[f] = kills(os.path.join(HERE, '..', f))
    except Exception as e: print('ERR', f, e)
sat = [d for d in inst if d['file'] in tab and max(tab[d['file']][1].values()) <= 3]
print('instances satisfying S:', len(sat), ' files satisfying S:', len({d['file'] for d in sat}), 'of', len(tab))
print('instance kill_i histogram (all):', sorted(collections.Counter(d['kill_i'] for d in inst).items())[:12], '...')
if sat:
    print('min conclusion kill among S-instances:', min(d['conc'] for d in sat))
    print('S-instances with twokill False (isolated):', sum(1 for d in sat if not d['twokill']))
    print('S-instances: by (wp, ver):', collections.Counter((d['wp'], d['ver']) for d in sat))
    print('S-instances sorter flags:', collections.Counter(d['sorter'] for d in sat))
    print('conclusion kill histogram:', sorted(collections.Counter(d['conc'] for d in sat).items()))
    print('files:', sorted({d['file'] for d in sat}))
nonsat = [d for d in inst if d['file'] in tab and max(tab[d['file']][1].values()) > 3]
print('instances violating S:', len(nonsat), ' of which isolated (twokill False):', sum(1 for d in nonsat if not d['twokill']), ' min conc among them', min(d['conc'] for d in nonsat))
print('all isolated instances:', sum(1 for d in inst if not d['twokill']), ' their files:', sorted({d['file'] for d in inst if not d['twokill']}))
print('max over all instances of (max single-top kill):', max(max(tab[d['file']][1].values()) for d in inst if d['file'] in tab))
print('min of max-single-top-kill over files:', min(max(v[1].values()) for v in tab.values()))
