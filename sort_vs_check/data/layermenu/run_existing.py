"""Existing families evaluated on the full layer menu: keyfix adv_*/gen_*/plain_*, blockzero bz_4_3_1."""
import sys, os, json, glob
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'twokey'))
import lm, kf, func_n
ctxs = {}
def run(name, c):
    key = (c['n'], c['w'])
    if key not in ctxs: ctxs[key] = lm.Ctx(*key)
    r = ctxs[key].report(c)
    print(f"{name:26s} (n,w')={key} N={r['N']:5d} Zmax={r['zmax']:4d} [{r['zarg']}] menu_max={r['mmax']:4d} [{r['marg']}] menu_min={r['mmin']} 4(n-1)={4*(key[0]-1)}", flush=True)
for f in sorted(glob.glob(os.path.join(HERE, '..', 'keyfix', '*.json'))):
    d = json.load(open(f))
    if not isinstance(d, dict) or 'gates' not in d or d['n'] < 3: continue
    d['gates'] = [(tuple(op), a, b) for op, a, b in d['gates']]
    run(os.path.basename(f)[:-5], d)
for name in ['bz_4_3_1']:
    c = func_n.bz_to_kf(os.path.join(HERE, '..', 'blockzero', 'sorter_4_3_1.json')); run(name, c)
