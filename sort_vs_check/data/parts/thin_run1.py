"""Tasks 1+2: top-layer kill >=5 check and open-case enumeration. usage: thin_run1.py"""
import sys, json, collections, time
import numpy as np
import thin_lib as TL
from thin_lib import norm

def analyze(w, gates, tt):
    ctx = tt.ctx; x, y = 0, w
    F = evaluate_tables(tt, gates)
    N, Np, dead = TL.peel_kill(tt, F, [x, y])
    cl = TL.classes(tt, F)
    # two-var classes
    tv = {}
    for n, ix in cl.items():
        f = F[ix[0]]
        if all(not tt.dep(f, v) for v in range(tt.V) if v not in (x, y)): tv[n] = ix[0]
    sym = {n: tt.sym2(F[ix[0]], x, y) for n, ix in cl.items()}
    out = {'N': N, 'kill': N - Np, 'dead': dead, 'cl': cl, 'F': F, 'tv': tv, 'premises': []}
    for n, ix in cl.items():
        if sym[n]: continue
        gi = ix[0]; g = F[gi]
        for t_, tp in ((x, y), (y, x)):
            ok = True
            for c in (0, 1):
                gc = tt.fix(g, [t_], c)
                if tt.triv(gc): continue
                nn = norm(gc)
                if not any(sym[m] and norm(tt.fix(F[jx[0]], [t_], c)) == nn for m, jx in cl.items()): ok = False; break
            if not ok: continue
            K = set(tv) | {n}
            Sp = [tt.fix(f, [t_], 0) for f in F]
            ms = TL.masked(tt, Sp, tp, 0)
            out['premises'].append({'g': gi, 'gn': n, 't': t_, 'tp': tp, 'K': len(K), 'masked': ms})
    return out

def evaluate_tables(tt, gates):
    return TL.evaluate(tt.ctx, gates)[tt.V:]

if __name__ == '__main__':
    fams = TL.build_fams(); tts = {}
    rows = []
    kills = collections.Counter(); opencases = []
    t0 = time.time()
    for f in fams:
        w = f['w']; tt = tts.setdefault(w, TL.T(w))
        for vn, gs in TL.variants(w, TL.gl(f)).items():
            r = analyze(w, gs, tt)
            kills[(w, r['kill'])] += 1
            npre = len(r['premises']); n3 = [p for p in r['premises'] if p['K'] == 3]
            n3m = [p for p in n3 if p['masked']]
            rows.append((f['name'], vn, w, r['N'], r['kill'], npre, len(n3), len(n3m)))
            for p in n3m: opencases.append((f['name'], vn, w, r['N'], r['kill'], p))
        if time.time() - t0 > 540: print('TIMEOUT at', f['name']); break
    print('kill histogram by (w,kill):', sorted(kills.items()))
    print('rows', len(rows), 'with any premise', sum(1 for r in rows if r[5]), 'K=3', sum(1 for r in rows if r[6]), 'K=3&masked', sum(1 for r in rows if r[7]))
    print('open cases (family variants):', len(opencases))
    import pickle
    pickle.dump([(a, b, c, d, e, {k: v for k, v in p.items()}) for a, b, c, d, e, p in opencases], open('thin_open.pkl', 'wb'))
    json.dump(rows, open('thin_run1_rows.json', 'w'))
    # min kill rows
    for r in rows:
        if r[4] < 5: print('KILL<5', r)
