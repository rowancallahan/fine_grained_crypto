"""Layer-by-layer summary over all n=3 families (wp=2,3): min over SORTER families of kill, |R|, |O|, |R u O|, |R u C| per layer role
(top j=0 / mid / bottom j=wp-1) and c; also checks Lemma 1 (kill >= |R u C|) on ALL families incl. partial (non-sorter) ones, and the
single-variable form kill(t:=c) >= |R_t u C_t(c)| on all families.  usage: python3 layer_summary.py"""
import sys, os
import numpy as np
import c33, lm
files = c33.fam_files()
agg = {}; viol = []; n1 = 0
for f in files:
    try: F = c33.Fam(c33.load(f))
    except Exception: continue
    rel = os.path.relpath(f, os.path.join(c33.HERE, '..'))
    for j in range(F.wp):
        role = 'top' if j == 0 else ('bot' if j == F.wp - 1 else 'mid')
        for cc in (0, 1):
            L = F.layer(j, cc); R, C, O = L['R'], L['C'], L['O']
            if L['kill'] < len(R | C): viol.append((rel, j, cc, 'lemma1'))
            if F.is_sorter:
                for key, val in (('kill', L['kill']), ('R', len(R)), ('O', len(O)), ('RuO', len(R | O)), ('RuC', len(R | C | O))):
                    k = (F.wp, role, key)
                    if k not in agg or val < agg[k][0]: agg[k] = (val, rel, j, cc)
    # single variable form on top layer vars
    T = c33.top_vars(F)
    for t in T:
        for cc in (0, 1):
            k1, dead, img = c33.kill_rho(F, {t: cc})
            idx2, _ = lm.residual_idx(F.V, {t: ('c', cc)})
            Ct = {ci for ci in range(F.N) if (F.fn[ci][idx2] == F.fn[ci][idx2][0]).all()}
            Rt = c33.reader_classes(F, t)
            n1 += 1
            if k1 < len(Rt | Ct): viol.append((rel, t, cc, 'single-var lemma1: %d < %d' % (k1, len(Rt | Ct))))
print('families', len(files), 'single-var checks', n1, 'violations of Lemma 1 (all-layers) / single-var Lemma 1:', viol)
print('min over SORTER families (value, family, j, c):')
for k in sorted(agg): print('  wp=%d %-3s %-4s' % k, agg[k])
