import sys, time
from an import *
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
import os
RMODE = os.environ.get('RMODE', 'all')
print('RMODE', RMODE)
TARGET = float(sys.argv[1]) if len(sys.argv) > 1 else 4.0
names = sys.argv[2].split(',')
CAP = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
FSETS = sys.argv[4].split(',') if len(sys.argv) > 4 else ['A', 'B', 'C', 'D']
def deptype(t, m, l):
    a, b = 2 * l, 2 * l + 1
    s = support(t, m)
    ia, ib = a in s, b in s
    if not ia and not ib: return 0
    if ia and not ib: return 1
    if ib and not ia: return 2
    # both: xor-only?
    ok = True
    for r in range(1 << m):
        if not (r >> a) & 1 and not (r >> b) & 1:
            if ((t >> (r | 1 << a)) & 1) != ((t >> (r | 1 << b)) & 1) or ((t >> r) & 1) != ((t >> (r | 1 << a | 1 << b)) & 1): ok = False; break
    return 3 if ok else 4
def levdeg(t, m, l):
    A = anf(t, m); a, b = 2 * l, 2 * l + 1
    return max([((r >> a) & 1) + ((r >> b) & 1) for r in range(1 << m) if A[r]] + [0])
fcache = {}
def feats(t, w, out):
    k = (t, w)
    if k in fcache: return fcache[k]
    m = 2 * w
    lv = sorted(set(i // 2 for i in support(t, m)))
    top = deptype(t, m, 0); bot = deptype(t, m, w - 1)
    iv_ = invars(m); gtb = iv_[2 * (w - 1)] & ~iv_[2 * (w - 1) + 1]
    d = dict(waste=int(lv == [w - 1] and t != gtb), purebot=int(lv == [w - 1]), isout=int(t == out), top=top, bot=bot, nlev=min(len(lv), 3), alllev=int(len(lv) == w), deep=min(w - 1 - max(lv), 2), shallow=min(min(lv), 2),
             deg=min(deg(t, m), 4), topdeg=levdeg(t, m, 0), botdeg=levdeg(t, m, w - 1))
    fcache[k] = d; return d
FS = {'R': ('waste',), 'P': ('purebot',), 'T': 'TT', 'A': ('deep', 'top'), 'B': ('isout', 'top', 'bot'), 'C': ('isout', 'top', 'bot', 'nlev', 'alllev', 'deep', 'shallow', 'deg', 'topdeg', 'botdeg'),
      'D': ('deep', 'shallow', 'deg'), 'E': ('isout', 'top', 'bot', 'deg', 'deep')}
# ---- dataset with closure
data = {}  # (w, fam) -> origin
def addfam(w, f, origin):
    k = (w, f)
    if k in data: return
    data[k] = origin
import random
rnd = random.Random(1)
for nm in names:
    n, outs, res, st = load(nm); w = n // 2
    fl = [f for _, f, _ in res]
    if len(fl) > CAP: fl = rnd.sample(fl, CAP)
    for f in fl: addfam(w, f, nm)
resid = {}
todo = list(data.keys())
while todo:
    w, f = todo.pop()
    if w == 1: continue
    lst = []
    for nm, fix, sw in le_restrictions(w):
        if RMODE == 'bottom' and not (nm.startswith('tie%d' % (w - 1)) or nm.startswith('bot')): continue
        if RMODE == 'top' and not nm.startswith('tie0'): continue
        rf, m = residual_family(f, 2 * w, fix, swap=sw)
        lst.append((nm, rf))
        if (w - 1, rf) not in data:
            data[(w - 1, rf)] = 'res'; todo.append((w - 1, rf))
    resid[(w, f)] = lst
cnt = Counter((w, len(f), o) for (w, f), o in data.items())
print('dataset:', sorted(cnt.items()))
OUT = {w: norm(spec_le(w)[1][0], 2 * w) for w in (1, 2, 3, 4)}
bad = [(w, f) for (w, f) in data if OUT[w] not in f]
print('families missing the output class:', len(bad))
# class-count facts
for w in (2, 3):
    ks = [k for k in data if k[0] == w]
    if not ks: continue
    bk = Counter()
    for k in ks:
        bk[(len(k[1]), max(len(k[1]) - len(rf) for _, rf in resid[k]))] += 1
    print(' w=%d (family size, best plain kill): ' % w, sorted(bk.items()))
for fsname in FSETS:
    fs = FS[fsname]
    fid = {}
    def fv(t, w):
        if fs == 'TT': key = (w, t)
        else:
            d = feats(t, w, OUT[w]); key = tuple(d[x] for x in fs)
        if key not in fid: fid[key] = len(fid)
        return fid[key]
    rows = []  # (coef dict over weights, zindex or None, rhs)
    zcount = 0; groups = []
    famvec = {}
    for (w, f) in data:
        c = Counter(fv(t, w) for t in f); famvec[(w, f)] = c
    nW = len(fid)
    cons = []
    for (w, f) in data:
        c = famvec[(w, f)]
        if w == 1:
            cons.append((dict(c), None, 1.0)); continue
        zs = []
        for nm, rf in resid[(w, f)]:
            d = Counter(c); d.subtract(famvec[(w - 1, rf)])
            cons.append((dict(d), zcount, None)); zs.append(zcount); zcount += 1
        groups.append(zs)
    N = nW + zcount; M = 12.0
    A = lil_matrix((len(cons) + len(groups), N)); lo = np.zeros(len(cons) + len(groups))
    for i, (d, z, rhs) in enumerate(cons):
        for k, v in d.items():
            if v: A[i, k] = v
        if z is None: lo[i] = rhs
        else: A[i, nW + z] = -(TARGET + M); lo[i] = -M
    for j, zs in enumerate(groups):
        for z in zs: A[len(cons) + j, nW + z] = 1
        lo[len(cons) + j] = 1
    integ = np.array([0] * nW + [1] * zcount)
    t0 = time.time()
    # objective: maximise total weight (prefer weights near 1)
    r = milp(c=np.array([-1.0] * nW + [0.0] * zcount), constraints=LinearConstraint(A.tocsr(), lo, np.inf), integrality=integ, bounds=Bounds(0, 1), options={'time_limit': 240})
    print('feature set', fsname, fs, ': #feature vectors', nW, '#binaries', zcount, 'status:', r.status, r.message[:60], 'time %.1f' % (time.time() - t0))
    if r.x is not None:
        wv = r.x[:nW]
        inv = {v: k for k, v in fid.items()}
        low = [(inv[i], round(wv[i], 3)) for i in range(nW) if wv[i] < 0.999]
        print('  FEASIBLE. weights below 1 (%d of %d):' % (len(low), nW), low[:40])
        # which restriction chosen for size-opt families
        ch = Counter()
        zi = 0
        for (w, f) in data:
            if w == 1: continue
            for nm, rf in resid[(w, f)]:
                if r.x[nW + zi] > 0.5: ch[(w, nm)] += 1
                zi += 1
        print('  chosen restrictions:', sorted(ch.items()))
        # min Phi by (w,size)
        ph = {}
        for (w, f) in data:
            p = sum(wv[k] * v for k, v in famvec[(w, f)].items()); key = (w, len(f))
            ph[key] = min(ph.get(key, 99), round(p, 3))
        print('  min Phi by (w,size):', sorted(ph.items()))
