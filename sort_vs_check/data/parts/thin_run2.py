"""Task 2: details of the open cases (w=2)."""
import pickle, collections, itertools, sys
import numpy as np
import thin_lib as TL
from thin_lib import norm
fams = {f['name']: f for f in TL.build_fams()}
o = pickle.load(open('thin_open.pkl', 'rb'))
w = 2; tt = TL.T(w); V = 4
VN = ['a0', 'a1', 'b0', 'b1']
def anf(f):
    # truth table over rows (bit V-1-v = var v) -> ANF string
    c = f.astype(np.int64).copy()
    for v in range(V):
        sh = V - 1 - v
        for r in range(16):
            if (r >> sh) & 1: c[r] ^= c[r ^ (1 << sh)]
    terms = []
    for r in range(16):
        if c[r]:
            vs = [VN[v] for v in range(V) if (r >> (V - 1 - v)) & 1]
            terms.append('*'.join(vs) if vs else '1')
    return ' + '.join(terms) if terms else '0'
def nf(f): return anf(f if not f[0] else f ^ 1)
def role(tt, F, n, ix, outs_norm, gn, tvset):
    r = []
    f = F[ix[0]]
    if n == gn: r.append('g')
    if n in tvset:
        a = norm(tt.ctx.var[0] & tt.ctx.var[2]); o_ = norm(tt.ctx.var[0] | tt.ctx.var[2])
        r.append('AND' if n == a else 'OR' if n == o_ else 'KSet-2var')
    if n in outs_norm: r.append('out:' + ','.join(outs_norm[n]))
    return '/'.join(r) if r else '-'
def run():
    seen = collections.defaultdict(list)
    report = []
    for name, vn, w_, N, kill, p in o:
        f = fams[name]; gs = TL.variants(w, TL.gl(f))[vn]
        F = TL.evaluate(tt.ctx, gs)[V:]; cols = TL.evaluate(tt.ctx, gs)
        outs = TL.find_outputs(tt.ctx, cols)
        T = TL.targets(tt.ctx); outs_norm = {}
        for k, tg in enumerate(T):
            outs_norm.setdefault(norm(tg), []).append(('min%d' % k) if k < w else ('max%d' % (k - w)))
        cl = TL.classes(tt, F); x, y = 0, 2
        t_, tp = p['t'], p['tp']
        tvset = set(n for n, ix in cl.items() if all(not tt.dep(F[ix[0]], v) for v in range(V) if v not in (x, y)))
        gn = p['gn']
        # step 1: t:=0 ; step 2: tp:=0
        N1, N1p, d1 = TL.peel_kill(tt, F, [t_])
        Sp = [tt.fix(f_, [t_]) for f_ in F]
        N2, N2p, d2 = TL.peel_kill(tt, Sp, [tp])
        # masking gate in S'
        gi, ws, typ, c1, c2 = p['masked'][0]
        gm = Sp[gi]
        # identify dead classes of step1 / step2 as S-classes
        d1n = {norm(F[i]) for i, k, a in d1}
        # step2 dead are classes of Sp; map to S class via gate idx (same index)
        d2n = {norm(F[i]) for i, k, a in d2}
        rec = {'name': name, 'vn': vn, 't': VN[t_ if t_ == 0 else 2], 'N': N, 'kill': kill, 'k1': N1 - N1p, 'k2': N2 - N2p, 'typ': typ, 'ws': ws[:6],
               'gm': nf(gm), 'dead1': [], 'dead2': []}
        for lst, key in ((d1, 'dead1'), (d2, 'dead2')):
            for i, kd, amb in lst:
                n = norm(F[i]); rec[key].append((role(tt, F, n, cl[n], outs_norm, gn, tvset), kd, nf(F[i]), (nf(Sp[i]) if key == 'dead2' else nf(tt.fix(F[i], [t_]))), amb))
        report.append(rec)
    return report
if __name__ == '__main__':
    rep = run()
    pickle.dump(rep, open('thin_open_report.pkl', 'wb'))
    for r in rep:
        print('==', r['name'][-40:], r['vn'], 't=', r['t'], 'N', r['N'], 'kill', r['kill'], 'k1', r['k1'], 'k2', r['k2'], 'mask', r['typ'], 'g\'=', r['gm'], r['ws'])
        for key in ('dead1', 'dead2'):
            for d in r[key]: print('   ', key, d)
