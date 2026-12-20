import sys
from an import *
names = sys.argv[1].split(',')
data = {}
for nm in names:
    n, outs, res, st = load(nm); w = n // 2
    for _, f, _ in res: data.setdefault((w, f), nm)
resid = {}; todo = list(data)
def botres(w):
    return [x for x in le_restrictions(w) if x[0].startswith('tie%d' % (w - 1)) or x[0].startswith('bot')]
while todo:
    w, f = todo.pop()
    if w == 1: continue
    lst = []
    for nm, fix, sw in botres(w):
        rf, m = residual_family(f, 2 * w, fix, swap=sw); lst.append((nm, rf))
        if (w - 1, rf) not in data: data[(w - 1, rf)] = 'res'; todo.append((w - 1, rf))
    resid[(w, f)] = lst
sup = {}
def wt(t, w, rule):
    m = 2 * w
    k = (t, w)
    if k not in sup: sup[k] = sorted(set(i // 2 for i in support(t, m)))
    lv = sup[k]
    iv = invars(m); gtb = iv[2 * (w - 1)] & ~iv[2 * (w - 1) + 1]
    if rule == 'R': return 0 if (lv == [w - 1] and t != gtb) else 1
    if rule == 'R2':  # also discount classes that depend on bottom level only through... (bottom-pure times top-tie indicator)
        return 0 if (lv == [w - 1] and t != gtb) else 1
    return 1
for rule in ('ones', 'R'):
    viol = Counter(); tot = Counter(); exs = []
    for (w, f), o in data.items():
        P = sum(wt(t, w, rule) for t in f)
        key = (w, len(f), o); tot[key] += 1
        if w == 1:
            if P < 1: viol[key] += 1
            continue
        best = max(P - sum(wt(t, w - 1, rule) for t in rf) for nm, rf in resid[(w, f)])
        if best < 4:
            viol[key] += 1
            if len(exs) < 3: exs.append((w, sorted(f), best))
    print('rule', rule, ': violations by (w,size,origin):', sorted(viol.items()))
    print('     totals:', sorted(tot.items()))
    for e in exs: print('     example', e)
