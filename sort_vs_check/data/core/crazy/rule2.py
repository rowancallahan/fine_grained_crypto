from an import *
exec(open('rule.py').read().split("for rule in")[0].replace("names = sys.argv[1].split(',')", "names=['LE3_10']"))
def desc(t, w):
    m = 2 * w; s = support(t, m); nm = ['a0', 'b0', 'a1', 'b1', 'a2', 'b2']
    return '{%s}deg%d' % (','.join(nm[i] for i in s), deg(t, m))
for (w, f), o in data.items():
    if w != 3 or o != 'LE3_10': continue
    P = sum(wt(t, w, 'R') for t in f)
    best = max(P - sum(wt(t, w - 1, 'R') for t in rf) for nm, rf in resid[(w, f)])
    if best >= 4: continue
    print('FAMILY Phi=%d size=%d' % (P, len(f)), [desc(t, 3) for t in sorted(f)])
    for nm, rf in resid[(w, f)]:
        print('   ', nm, 'residual classes', len(rf), 'Phi', sum(wt(t, 2, 'R') for t in rf), [(desc(t, 2), wt(t, 2, 'R'), t) for t in sorted(rf)])
    # top tie for comparison
    for nm, fix, sw in le_restrictions(3)[:4]:
        rf, m = residual_family(f, 6, fix); print('    [', nm, 'plain residual classes', len(rf), ']')
