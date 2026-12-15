"""NAND study driver.  Usage:
  python nand_study.py kill n w       # baselines + annealed sorters/checkers + kill tables -> nand/kill_n_w.json
  python nand_study.py mask n w       # XOR masking experiment -> nand/mask_n_w.json
  python nand_study.py checker        # exact/resynth NAND checker tightening -> nand/checker.json
  python nand_study.py report         # nand_study.md
Env SCALE multiplies annealing time budgets."""
import sys, os, json, time, random, zlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from circ import Circ, verify
import programs as P, tricks as T, sidebases as SB
import nand_tools as NT

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'nand')
SCALE = float(os.environ.get('SCALE', '1'))
AXES = ('bit', 'key', 'layer')


def log(*a):
    print(time.strftime('%H:%M:%S'), *a, flush=True)


def nandify(c, kind, n, w):
    d = NT.nand_cleanup(SB.to_nand(c))
    verify(d, kind, n, w)
    return d


def sorter_families(n, w):
    d = {}
    nets = {'batcher': P.net_batcher(n), 'insertion': P.net_insertion(n)}
    for nn, net in nets.items():
        if nn == 'insertion' and n == 2: continue
        for cn, f in [('tie', P.cmpx_tie), ('shared', P.cmpx_shared), ('mux', P.cmpx_mux), ('andmin', P.cmpx_andmin)]:
            if nn == 'insertion' and cn in ('shared', 'andmin'): continue
            d[f'{nn}+{cn}'] = P.sorter_with(n, w, net, f)
    if w == 2: d['batcher+box22'] = P.sorter_net(n, 2, nets['batcher'], 'box')
    if w == 1: d['count'] = P.sorter_1bit_best(n)
    if 2 <= w <= 3 and n * (1 << w) <= 4096:
        try: d['bucket'] = T.build_bucket(n, w)[0]
        except Exception: pass
    return d


def checker_families(n, w):
    d = {'ripple': P.checker_ripple(n, w), 'maj': P.checker_maj(n, w)}
    if w == 2: d['checkertwo'] = P.checker_k2(n)
    return d


def kill_rec(c, n, w, name, kind):
    K = NT.Kill(c, n, w)
    tb = K.table(AXES, ('sem', 'plain'))
    return {'name': name, 'kind': kind, 'size': c.size, 'Ncls': K.Ncls, 'exact': K.exact,
            'kill': {ax: {kd: list(v) for kd, v in d.items()} for ax, d in tb.items()}}


def axis_obj(n, w, ax):
    def f(c):
        return NT.Kill(c, n, w).table((ax,), ('sem',))[ax]['sem'][0]
    return f


def job_kill(n, w):
    N = n * w
    res = {'n': n, 'w': w, 'sorters': [], 'checkers': [], 'scale': SCALE}
    circs = {}
    # ---- baselines
    for kind, fam in (('sort', sorter_families(n, w)), ('check', checker_families(n, w))):
        best = None
        for nm, c in fam.items():
            d = nandify(c, kind, n, w)
            rec = kill_rec(d, n, w, nm, kind)
            res['sorters' if kind == 'sort' else 'checkers'].append(rec)
            circs[(kind, nm)] = d
            if best is None or d.size < best[1].size: best = (nm, d)
        circs[(kind, 'BASE')] = best[1]
        res[kind + '_base_best'] = [best[0], best[1].size]
        log(f'({n},{w}) {kind} baseline best {best[0]} {best[1].size}')
    # ---- checkers: size annealing
    t0 = 20 + 0.1 * circs[('check', 'BASE')].size
    cb = circs[('check', 'BASE')]
    c2, f, _ = NT.anneal(cb, 'check', n, w, lambda c: c.size, cb.size + 1, time.time() + t0 * SCALE, seed=11)
    verify(c2, 'check', n, w)
    res['checkers'].append(kill_rec(c2, n, w, 'annealed', 'check'))
    circs[('check', 'annealed')] = c2
    log(f'({n},{w}) checker {cb.size} -> {c2.size}')
    # ---- sorters: size annealing then kill annealing
    sb = circs[('sort', 'BASE')]
    t0 = (25 + 0.4 * sb.size) * SCALE
    s1, f, _ = NT.anneal(sb, 'sort', n, w, lambda c: c.size, sb.size + 2, time.time() + t0, seed=21)
    verify(s1, 'sort', n, w)
    res['sorters'].append(kill_rec(s1, n, w, 'anneal_size', 'sort'))
    circs[('sort', 'anneal_size')] = s1
    log(f'({n},{w}) sorter {sb.size} -> {s1.size}')
    for ax in AXES:
        cur = s1
        for tag, cap in (('tight', s1.size), ('loose', int(1.25 * s1.size + 0.99))):
            tk = (15 + 0.2 * s1.size) * SCALE
            b, fb, _ = NT.anneal(cur, 'sort', n, w, axis_obj(n, w, ax), cap, time.time() + tk,
                                 seed=zlib.crc32(f"{ax}{tag}{n}{w}".encode()) % 1000)
            verify(b, 'sort', n, w)
            nm = f'anneal_{ax}_{tag}'
            res['sorters'].append(kill_rec(b, n, w, nm, 'sort'))
            circs[('sort', nm)] = b
            log(f'({n},{w}) {nm}: size {b.size} kill {fb}')
            cur = b
    for (kind, nm), c in circs.items():
        json.dump(c.to_json(kind, n, w), open(f'{OUT}/circ_{kind}_{n}_{w}_{nm}.json', 'w'))
    json.dump(res, open(f'{OUT}/kill_{n}_{w}.json', 'w'))
    log(f'({n},{w}) kill done')


def max_kill(c, n, w, axes=AXES):
    tb = NT.Kill(c, n, w).table(axes, ('sem',))
    return {ax: tb[ax]['sem'][0] for ax in axes}


def max_plain(c, n, w, axes=AXES):
    tb = NT.Kill(c, n, w).table(axes, ('plain',))
    return {ax: tb[ax]['plain'][0] for ax in axes}


def job_mask(n, w):
    """masking of the best annealed sorter (size) with k masks, greedy over random candidates"""
    rng = random.Random(5)
    c0 = NT.nand_cleanup(Circ.from_json(json.load(open(f'{OUT}/circ_sort_{n}_{w}_anneal_size.json'))))
    base = max_kill(c0, n, w)
    out = {'n': n, 'w': w, 'base_size': c0.size, 'base_kill': base, 'base_plain': max_plain(c0, n, w), 'rows': []}
    ncand = 25
    for k in (1, 2, 4, 8):
        for mode in ('random', 'greedy'):
            cur = c0
            for _ in range(k):
                best = None
                for t in range(1 if mode == 'random' else ncand):
                    d = NT.mask_circuit(cur, 1, rng)
                    mk = max_plain(d, n, w)
                    score = sum(mk.values())
                    if best is None or score < best[0]: best = (score, d, mk)
                cur = best[1]
            verify(cur, 'sort', n, w)
            mk = max_kill(cur, n, w)
            row = {'k': k, 'mode': mode, 'size': cur.size, 'overhead': cur.size - c0.size, 'kill': mk,
                   'plain': max_plain(cur, n, w)}
            out['rows'].append(row)
            log(f'mask ({n},{w}) k={k} {mode}: size {cur.size} sem {mk} plain {row["plain"]}')
    json.dump(out, open(f'{OUT}/mask_{n}_{w}.json', 'w'))


def cmp_target(w):
    """[a <= b], inputs: a bits (MSB first) at 0..w-1, b bits at w..2w-1"""
    rows = list(range(1 << (2 * w)))
    def val(x):
        a = b = 0
        for j in range(w):
            a = 2 * a + ((x >> j) & 1); b = 2 * b + ((x >> (w + j)) & 1)
        return int(a <= b)
    return rows, [[val(x) for x in rows]]


def job_checker():
    res = {'pair': {}, 'step': {}, 'full': {}}
    tmo = 300 * SCALE
    # per-pair [a<=b]
    for w in range(1, 5):
        base = nandify(P.checker_maj(2, w), 'check', 2, w)
        rows, T_ = cmp_target(w)
        rec = {'baseline': base.size, 'exact': None, 'status': None, 'unsat_below': None}
        status, lo = 'optimal', 0
        found = None
        for s in range(0, base.size):
            r = NT.nand_synth(2 * w, rows, T_, s, timeout=tmo if w <= 3 else 600 * SCALE)
            log(f'pair w={w} s={s} {r[0]}')
            if r[0] == 'SAT':
                NT.check_nand_synth(2 * w, rows, T_, r[1], r[2]); found = (s, r); break
            if r[0] == 'UNSAT' and status == 'optimal': lo = s + 1
            if r[0] == 'TIMEOUT': status = 'upper-bound'
            if r[0] == 'TIMEOUT' and s >= base.size - 3: break
        if found:
            rec['exact'] = found[0]; rec['status'] = status
        rec['unsat_below'] = lo        # all s < lo proven UNSAT (no circuit with s gates)
        # window resynth / annealing from baseline
        best = base
        for sd in range(2):
            c2, f, _ = NT.anneal(best, 'check', 2, w, lambda c: c.size, best.size, time.time() + (40 + 20 * w) * SCALE, seed=sd)
            verify(c2, 'check', 2, w)
            if c2.size < best.size: best = c2
        rec['anneal'] = best.size
        json.dump(best.to_json('check', 2, w), open(f'{OUT}/pair_best_w{w}.json', 'w'))
        res['pair'][w] = rec
        log(f'pair w={w}: {rec}')
        json.dump(res, open(f'{OUT}/checker.json', 'w'))
    # ripple step r' = [a<b] | ([a==b] & r): inputs (a, b, r); LSB step with r from lower bits
    rows = list(range(8))
    Tst = [[int((x & 1) < ((x >> 1) & 1) or ((x & 1) == ((x >> 1) & 1) and (x >> 2) & 1)) for x in rows]]
    for s in range(0, 12):
        r = NT.nand_synth(3, rows, Tst, s, timeout=120)
        if r[0] == 'SAT': res['step']['cost'] = s; log('step', s); break
    # full checkers for small n, w
    for (n, w) in [(3, 1), (4, 1), (5, 1), (3, 2), (4, 2), (3, 3), (5, 2), (4, 3)]:
        base = nandify(P.checker_maj(n, w) if w > 1 else P.checker_ripple(n, w), 'check', n, w)
        rec = {'baseline': base.size}
        if n * w <= 6:
            rows = list(range(1 << (n * w)))
            from circ import target_tables
            Tt = target_tables('check', n, w)
            Tt = [[(Tt[0] >> x) & 1 for x in rows]]
            lo = 0; found = None
            for s in range(0, base.size):
                r = NT.nand_synth(n * w, rows, Tt, s, timeout=240 * SCALE)
                log(f'full ({n},{w}) s={s} {r[0]}')
                if r[0] == 'SAT': found = s; break
                if r[0] == 'UNSAT': lo = s + 1
                else: break
            rec['exact'] = found; rec['unsat_below'] = lo
        best = base
        for sd in range(2):
            c2, f, _ = NT.anneal(best, 'check', n, w, lambda c: c.size, best.size, time.time() + (40 + 8 * n * w) * SCALE, seed=sd)
            verify(c2, 'check', n, w)
            if c2.size < best.size: best = c2
        rec['anneal'] = best.size
        json.dump(best.to_json('check', n, w), open(f'{OUT}/full_best_{n}_{w}.json', 'w'))
        res['full'][f'{n},{w}'] = rec
        log(f'full ({n},{w}) {rec}')
        json.dump(res, open(f'{OUT}/checker.json', 'w'))


if __name__ == '__main__':
    os.makedirs(OUT, exist_ok=True)
    cmd = sys.argv[1]
    if cmd == 'kill': job_kill(int(sys.argv[2]), int(sys.argv[3]))
    elif cmd == 'mask': job_mask(int(sys.argv[2]), int(sys.argv[3]))
    elif cmd == 'checker': job_checker()
    elif cmd == 'report': import nand_report; nand_report.main()
