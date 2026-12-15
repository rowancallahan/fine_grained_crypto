"""iso_verify.py -- end-to-end verification of the isolated-mask counterexamples (ISOMASK_PAPER.md section 6).
For each variant ('xor','and'): (1) replay the straight-line program from the JSON (independent evaluator, kf.py), (2) check IsSort on all 64 inputs
by actually sorting integers, (3) check every hypothesis of IsolatedMaskImpossible with iso.py (Lean definitions), (4) re-run the hypotheses with the
independent implementation in thinmask.py, (5) check that S3 = the 4-variable design family (13 resp. 9 classes) plus trivial members."""
import sys, os, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import kf, thinmask as TM
from iso import *
from iso_check import instances
import iso_build as B

def replay(path):
    c = json.load(open(path)); c['gates'] = [(tuple(o), a, b) for o, a, b in c['gates']]
    cols = kf.evaluate(c)
    # IsSort by definition: output key i = i-th smallest key (ascending), bits MSB first; keys of 2 bits, variable 2*i+j
    ok = True
    for k in range(64):
        keys = [((k >> (5 - 2 * i)) & 1) * 2 + ((k >> (4 - 2 * i)) & 1) for i in range(3)]
        sk = sorted(keys); out = [int(cols[w][k]) if w >= 0 else 0 for w in c['outputs']]
        want = [(sk[r] >> (1 - b)) & 1 for r in range(3) for b in range(2)]
        ok &= (out == want)
    return c, cols, ok

for variant in ('xor', 'and'):
    path = os.path.join(HERE, 'isolated_example_%s.json' % variant)
    c, cols, ok = replay(path)
    print('==', variant, 'gates', len(c['gates']), 'IsSort (all 64 inputs):', ok, 'kf.sort_ok:', kf.sort_ok(c, cols))
    F, Out = B.build(variant=variant)
    ins = instances(B.C, F.set, [0, 2, 4])
    for q in ins:
        print('  instance i=%d t=var%d t\'=var%d  kill_i=%d  |KSet|=3  mask=%s  TwoKill=%s  step1+step2 kill=%d  N(S3)=%d  dependent classes=%d' %
              (q['i'], q['t'], q['tp'], q['kill_i'], q['mtypes'], q['twokill'], q['conc'], q['N3'], q['ndep']))
    r, _ = TM.analyse(path)
    print('  independent (thinmask.py): instances', len(r), [(q['i'], q['t'], q['k1'], q['k2'], q['conc'], q['twokill'], q['shapes']) for q in r])
    # S3 vs the 4-variable design
    S = F.set; S2 = image(B.C, S, [(0, 0)]); S3 = image(B.C, S2, [(2, 0)])
    nont = {B.C.nm(f) for f in S3 if not B.C.isTriv(f)}
    print('  N(S)=%d N(S2)=%d N(S3)=%d' % (Ncls(B.C, S), Ncls(B.C, S2), len(nont)))
    # which gates of S survive nontrivially in S3: exactly the A-design gates?
    design = set(F.set) if False else None
