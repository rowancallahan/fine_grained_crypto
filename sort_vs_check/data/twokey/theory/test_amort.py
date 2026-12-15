"""Collect per-layer peel kills over all available families; test candidate amortisation inequalities."""
import sys, os, json, glob, random, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import peel, tk, kf
from adv_top import to_tk
HERE = peel.HERE
def from_genome(w, ops, A, B):
    return {'n': 2, 'w': w, 'gates': [(((o >> 3) & 1, (o >> 2) & 1, (o >> 1) & 1, o & 1), a, b) for o, a, b in zip(ops, A, B)], 'outputs': None}
fams = []
def add(label, c):
    try: r = peel.peel(c)
    except Exception as e: print('skip', label, e); return
    fams.append((label, c['w'], r['kills'], r['N'], [s['R+AO'] for s in r['stats']]))
import ls_peel_helpers as H
for w in (2, 3, 4, 5):
    for nm, c in (('xor', tk.ripple(w, 0)), ('mux', tk.ripple(w, 1)), ('prefix', tk.prefix_sorter(w))):
        add(f'{nm}{w}', c)
        for seed in range(4):
            add(f'mask_{nm}{w}_{seed}', H.mask_every_layer(c, w, random.Random(seed)))
            add(f'rand_{nm}{w}_{seed}', tk.ripple(w, 0 if nm != 'mux' else 1, random.Random(seed), 5) if nm != 'prefix' else c)
for i, c in enumerate(tk.load_json_circs(os.path.join(HERE, '..', 'experiments', 'circs_2_2_9.json'))): add(f'min22_{i}', c)
for f in glob.glob(os.path.join(HERE, 'theory', 'hunts3', '*.json')):
    try: d = json.load(open(f))
    except Exception: continue
    if 'ops' in d: add('anneal3_' + os.path.basename(f), from_genome(3, d['ops'], d['A'], d['B']))
for f in glob.glob(os.path.join(HERE, 'theory', 'hunts4', '*.json')):
    try: d = json.load(open(f))
    except Exception: continue
    if 'ops' in d: add('peelanneal_' + os.path.basename(f), from_genome(d['w'], d['ops'], d['A'], d['B']))
for f in glob.glob(os.path.join(HERE, 'theory', 'h1_w1_s*.out')) + glob.glob(os.path.join(HERE, 'theory', 'hunts2', '*.json')):
    for line in open(f):
        if line.startswith('{'):
            d = json.loads(line)
            if d.get('circuit'): add('sat2_' + os.path.basename(f), to_tk(d['circuit']))
print('families', len(fams))
by = collections.defaultdict(list)
for lab, w, ks, N, rs in fams: by[w].append((sum(ks), min(ks), lab, ks))
for w in sorted(by):
    a = min(by[w]); b = min(by[w], key=lambda t: t[1])
    print(f'w={w}: #fam {len(by[w])}  min sum-of-peel-kills {a[0]} ({a[2]} {a[3]}) vs 5(w-1)={5*(w-1)};  min single-layer kill {b[1]} ({b[2]} {b[3]})')
# candidate inequalities
viol = collections.Counter()
for lab, w, ks, N, rs in fams:
    if sum(ks) < 5 * (w - 1): viol['sum>=5(w-1)'] += 1
    for j in range(len(ks)):
        if ks[j] < 5: viol['k>=5'] += 1
        if ks[j] < 6: viol['k>=6'] += 1
        if j + 1 < len(ks) and ks[j] + ks[j + 1] < 10: viol['pair>=10'] += 1
        if j + 1 < len(ks) and ks[j] + ks[j + 1] < 12: viol['pair>=12'] += 1
print('violation counts (layers/pairs below threshold):', dict(viol))
# joint statistics: reader count |R u {A,O}| per layer vs kill of that layer
joint = collections.defaultdict(list)
for lab, w, ks, N, rs in fams:
    for j in range(len(ks)): joint[rs[j]].append(ks[j])
print('|R u AO| -> (count, min kill, max kill):', {k: (len(v), min(v), max(v)) for k, v in sorted(joint.items())})
allthin = [(lab, ks) for lab, w, ks, N, rs in fams if w >= 3 and all(r == 4 for r in rs)]
print('families with |R u AO| = 4 at EVERY peeled layer (w>=3):', len(allthin), ' min sum kills', min(sum(k) for l, k in allthin) if allthin else None, ' min layer kill', min(min(k) for l, k in allthin) if allthin else None)
# does k_j - |R u AO| >= 1 hold?  slack distribution
sl = collections.Counter()
for lab, w, ks, N, rs in fams:
    for j in range(len(ks)): sl[ks[j] - rs[j]] += 1
print('slack k_j-|R u AO| histogram:', sorted(sl.items()))
