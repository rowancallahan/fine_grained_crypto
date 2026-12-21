# data gathering: sorter circuits whose TOP pair has max_c D <= 5 (D as in degsix.py; checked again in Lean)
# usage: top5.py w2           -> all 9-gate SORT(2,2) families
#        top5.py w3 e T seed  -> resynthesise a 3-gate window of the repo SORT(2,3) circuit with 3+e slots
import sys, random, time, json; sys.path.insert(0, '../crazy'); sys.path.insert(0, '../weighted')
from tk import *
from an import restrict_fam
from compose import json2lib
def D(g, n, j, c):
    tts = lib.evalc(n, g); raw, m = restrict_fam(tts, n, {2*j: c, 2*j+1: c}); F = (1 << (1 << m)) - 1
    return sum(1 for a, b, op in g if raw[a] in (0, F) or raw[b] in (0, F) or raw[a] == raw[b] or raw[a] == (~raw[b]) & F)
out = {}
if sys.argv[1] == 'w2':
    n, o = lib.spec_sort(2, 2)
    res, st = lib.synth(n, 9, o, count=int(sys.argv[2]) if len(sys.argv) > 2 else 25, tlimit=300)
    for g, f, _ in res: out[f] = (g, [max(D(g, n, j, c) for c in (0, 1)) for j in range(2)])
    print('w2 families', len(res), st)
else:
    e, T, seed = int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]); rnd = random.Random(seed)
    base, _ = json2lib('../../machine/circuits/sort_2_3.json'); n, o = lib.spec_sort(2, 3); t0 = time.time(); pool = [base]
    while time.time() - t0 < T:
        g = rnd.choice(pool); tts = lib.evalc(n, g)[n:]; r = len(g); k = 3; i = rnd.randrange(0, r - k + 1)
        fixed = {n + jx: norm(t, n) for jx, t in enumerate(tts[:i])}
        fixed.update({n + i + k + e + jx: norm(t, n) for jx, t in enumerate(tts[i + k:])})
        res, st = lib.synth(n, r + e, o, count=5, tlimit=15, distinct=True, used=True, fixed=fixed)
        for gg, ff, _ in res:
            if ff in out: continue
            per = [max(D(gg, n, j, c) for c in (0, 1)) for j in range(3)]; out[ff] = (gg, per)
            if len(gg) == 17: pool.append(gg)
    print('w3 circuits', len(out))
low = [(g, p) for g, p in out.values() if p[0] <= 5]
print('top max_c D <= 5:', len(low), 'of', len(out))
json.dump([[[[u, v, list(op)] for u, v, op in g], p] for g, p in low], open('top5_%s.json' % '_'.join(sys.argv[1:]), 'w'))
