"""Classify classes dying under Z(j,c)/EQ(j) for every family; test inequalities I1..I5.
usage: python3 classify.py [files...]   (default: all families found)"""
import sys, os, json, glob, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'keyfix'))
import kf, lm

def analyse(c):
    n, wp = c['n'], c['w']; V = n * wp
    cols = kf.evaluate(c)
    if not kf.sort_ok(c, cols): return None
    G = np.stack(cols[V:]); NG = G.shape[0]
    norm = lm._norm_rows(G)
    triv0 = {np.packbits(np.zeros(G.shape[1], np.uint8)).tobytes()} | {r.tobytes() for r in lm._norm_rows(np.stack(cols[:V]))}
    key = [r.tobytes() for r in norm]
    cls = {}  # key -> list of gate indices
    for t, k in enumerate(key):
        if k not in triv0: cls.setdefault(k, []).append(t)
    keys = list(cls); N = len(keys)
    outw = {}  # output wire -> (i,j)
    for pos, wr in enumerate(c['outputs']): outw.setdefault(wr, []).append((pos // wp, pos % wp))
    # classes containing outputs, per column
    O = [set() for _ in range(wp)]; Oall = set()
    for ci, k in enumerate(keys):
        for t in cls[k]:
            for (i, j) in outw.get(V + t, []): O[j].add(ci)
    # readers: classes containing a gate with a direct input in layer j
    R = [set() for _ in range(wp)]
    for ci, k in enumerate(keys):
        for t in cls[k]:
            _, a, b = c['gates'][t]
            for x in (a, b):
                if 0 <= x < V: R[x % wp].add(ci)
    res = dict(n=n, wp=wp, N=N, O=[len(s) for s in O], R=[len(s) for s in R],
               OR=[len(O[j] | R[j]) for j in range(wp)], items={})
    ctx = lm.Ctx(n, wp)
    for it, (idx, trv) in zip(ctx.items, ctx.pre):
        if it['type'] not in ('Z', 'EQx'): continue
        j = it['j']
        img = {}
        for ci, k in enumerate(keys):
            t0 = cls[k][0]
            row = lm._norm_rows(G[t0:t0 + 1][:, idx])[0].tobytes()
            img.setdefault(row, []).append(ci)
        cnt = dict(out=0, reader=0, coll=0, other=0, coll_reader=0); pairs = []
        for row, cl in img.items():
            if row in trv:   # trivial image
                for ci in cl:
                    if ci in O[j]: cnt['out'] += 1
                    elif ci in R[j]: cnt['reader'] += 1
                    else: cnt['other'] += 1
            else:
                if len(cl) > 1:
                    # representative: prefer non-reader, non-output
                    cl2 = sorted(cl, key=lambda ci: (ci in R[j], ci in O[j], ci))
                    rep = cl2[0]
                    for ci in cl2[1:]:
                        cnt['coll'] += 1
                        if ci in R[j]: cnt['coll_reader'] += 1
                        pairs.append((ci, rep))
        cnt['kill'] = sum(cnt[x] for x in ('out', 'reader', 'coll', 'other'))
        cnt['pairs'] = pairs; res['items'][it['name']] = cnt
        assert cnt['kill'] == N - len({r for r in img if r not in trv}), 'kill mismatch'
        # sanity: kill >= |O_j u R_j|
        if it['type']=='Z': assert cnt['kill'] >= res['OR'][j], (it['name'], cnt['kill'], res['OR'])
    return res

def ineqs(res):
    n, wp = res['n'], res['wp']; w = wp - 1
    k = lambda nm: res['items'][nm]['kill']
    Z = [(k(f'Z{j}=0'), k(f'Z{j}=1')) for j in range(wp)]
    EQ = [k(f'EQ{j}=u') for j in range(wp)]
    I1 = sum(max(z) for z in Z) - 4 * (n - 1) * wp
    I2 = min(z[0] + z[1] for z in Z) - 2 * (2 * n + 1)
    I3 = min(min(z) - res['OR'][j] for j, z in enumerate(Z))
    I4 = sum(res['R'])
    I5 = max(max(Z[0]), max(Z[-1])) - (2 * n + 1)
    best = max(max(z) for z in Z)
    maxmin = max(min(z) for z in Z)   # best layer where both Z0,Z1 large
    return dict(I1=I1, I2=I2, I3=I3, I4=I4, I5=I5, maxZ=best, bestlayer_min=maxmin, Z=Z, EQ=EQ,
                maxall=max(max(z) for z in Z), maxitem=max(max(max(z) for z in Z), max(EQ)))

def fams():
    fs = []
    for pat in ['best_*.json', 'bestZ_*.json', 'ls_*.json', 'adv_*.json', 'bzfam/*.json', 'partial/*.json',
                '../keyfix/plain_*.json', '../keyfix/adv_*.json', '../keyfix/gen_*.json', 'nets/*.json']:
        fs += sorted(glob.glob(os.path.join(HERE, pat)))
    return fs

if __name__ == '__main__':
    files = sys.argv[1:] or fams()
    out = []
    for f in files:
        try: c = json.load(open(f))
        except Exception: continue
        if not isinstance(c, dict) or 'gates' not in c or 'n' not in c or c['n'] * c['w'] > 12: continue
        if c['w'] not in (2, 3) and c['n'] * c['w'] > 12: continue
        try: r = analyse(c)
        except AssertionError as e: print(os.path.relpath(f, HERE), 'ASSERT', e); continue
        if r is None: print(os.path.relpath(f, HERE), 'not a sorter'); continue
        q = ineqs(r); r.update(q); r['file'] = os.path.relpath(f, HERE); out.append(r)
        n, wp = r['n'], r['wp']
        print(f"{r['file']:34s} n={n} wp={wp} N={r['N']:4d} maxZ={q['maxZ']:4d} 2n+1={2*n+1} 4(n-1)={4*(n-1)} "
              f"I1slack={q['I1']:5d} I2slack={q['I2']:5d} I3min={q['I3']:4d} I5slack={q['I5']:4d} Rsum={q['I4']} |O|={r['O']} |R|={r['R']} |OuR|={r['OR']}")
    json.dump([{k: v for k, v in r.items() if k != 'items'} | {'items': {nm: {a: b for a, b in d.items() if a != 'pairs'} for nm, d in r['items'].items()}} for r in out],
              open(os.path.join(HERE, 'classify_out.json'), 'w'))

    print()
    for r in out:
        if r['N']>120: continue
        print(r['file'], 'N',r['N'])
        for nm,d in r['items'].items():
            if nm.startswith('Z'): print('  %-6s kill=%3d out=%d reader=%d other_triv=%d collide=%d (coll_reader=%d)'%(nm,d['kill'],d['out'],d['reader'],d['other'],d['coll'],d['coll_reader']))
