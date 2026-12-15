"""Table of N, N(S|L0), N(S|Hc), D and overlap counts for natural families.  python3 families.py > families.out"""
import random, sys, glob
from dl import *

def row(name, ctx, c):
    T = tables(c); r = analyze(ctx, c, T)
    assert r['sorter'] and r['ok_L0'] and r['ok_H0'] and r['ok_H1'], name
    ex = exact_outputs(ctx, c, T) if c.get('outputs') else None
    o0, o1 = r['ov_H0'], r['ov_H1']
    f = lambda o: f"{o['both']}/{o['onlyL0']}/{o['onlyHc']}/{o['neither']}"
    print(f"({ctx.n},{ctx.W}) | {name} | N={r['N']} | N0={r['N_L0']} | Nc0={r['N_H0']} Nc1={r['N_H1']} | D0={r['D_H0']} D1={r['D_H1']} | ov(both/L0only/Hconly/neither) c0={f(o0)} c1={f(o1)} | merges L0={r['m_L0']} c0={r['m_H0']} c1={r['m_H1']} | exact_out={ex}")
    return r

if __name__ == '__main__':
    rng = random.Random(1)
    for (n, W) in [(2, 2), (2, 4), (3, 2), (3, 4), (4, 2)]:
        ctx = Ctx(n, W)
        fams = {'ripple-xor': network(n, W, 0), 'ripple-mux': network(n, W, 1)}
        if n == 2:
            fams['lsb7w-3'] = from_sort2(W, 'lsb')
            if str(W) in json.load(open('sort2_msb.json')): fams['msb'] = from_sort2(W, 'msb')
        for f in glob.glob(f'plain_{n}_{W}.json'): fams['plain'] = from_plain(f)
        for k in (3, 10):
            for s in range(3): fams[f'xor+rand{k}s{s}'] = add_random(fams['ripple-xor'], k, random.Random(100 * k + s))
        for nm, c in fams.items(): row(nm, ctx, c)
    ctx = Ctx(2, 2); cs = all_9()
    rs = [analyze(ctx, c) for c in cs]
    print('(2,2) all', len(cs), 'optimal circuits: N', {r['N'] for r in rs})
    from collections import Counter
    key = lambda r: (r['N_L0'], r['N_H0'], r['N_H1'], r['D_H0'], r['D_H1'], tuple(r['ov_H0'].values()), tuple(r['ov_H1'].values()))
    for k, v in sorted(Counter(key(r) for r in rs).items()): print('  (N0,Nc0,Nc1,D0,D1,ov_c0(both,L0,Hc,none),ov_c1)=', k, 'x', v)
    assert all(r['ok_L0'] and r['ok_H0'] and r['ok_H1'] and r['sorter'] for r in rs)
