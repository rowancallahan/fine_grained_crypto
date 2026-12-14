"""Derive a checker from a sorter: cone of used wires + 0..2 extra gates (brute force).

Model.  A restricted sorter S|rho is evaluated bit-parallel on all 2^N' inputs; its wires are merged
into *classes* {f, ~f} (negations are free in B2: consumers absorb them), constants dropped.  Each
non-input class is one gate computed from the classes of the two operands of its smallest-cone
realisation; cone(class) = set of gate classes in its fan-in (including itself).  A target T (the
check function, or its complement) is
  g=0: a class                         cost |cone(a)|
  g=1: f(a,b)                          cost |cone(a) u cone(b)| + 1
  g=2: f2(f1(x,y), z), x,y,z classes   cost |cone(x) u cone(y) u cone(z)| + 2
(found exhaustively; inputs have empty cones).  derived = min cost, gain = |S| - derived.

Usage: python derive.py q1 [cell ...] | q2 [cell ...] | q3 [cell ...]      (cells like 2,2)
Outputs: derive/*.jsonl ; the report is written by derive_report.py -> derive.md
"""
import sys, os, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from circ import Circ, full_inputs, apply_tt, target_tables, simplify, verify, keyvals
import programs as P

OUT = os.path.join(HERE, 'derive')
os.makedirs(OUT, exist_ok=True)
INF = 10 ** 9


def pc(x): return bin(x).count('1')


# ---------------------------------------------------------------- realisable 3-variable tables
def _r_all():
    R = set()
    for f1 in range(16):
        for f2 in range(16):
            for (x, y, z) in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
                tt = 0
                for v in range(8):
                    vs = ((v >> 2) & 1, (v >> 1) & 1, v & 1)
                    h = (f1 >> (2 * vs[x] + vs[y])) & 1
                    if (f2 >> (2 * h + vs[z])) & 1: tt |= 1 << v
                R.add(tt)
    return R


R_ALL = _r_all()
_OK = {}


def ok3(care, val):
    k = (care, val)
    r = _OK.get(k)
    if r is None:
        r = _OK[k] = any(((t ^ val) & care) == 0 for t in R_ALL)
    return r


# ---------------------------------------------------------------- classes of a (restricted) circuit
class Cls:
    pass


def build(gates, in_vals, Nn):
    """gates: [a,b,tt] over old wires (old inputs 0..len(in_vals)-1); in_vals[p] = table over Nn inputs."""
    words, mask = full_inputs(Nn)

    def canon(t): return t ^ mask if t & 1 else t
    K = Cls()
    K.mask, K.Nn = mask, Nn
    K.tab, K.cone, K.pc, K.isg, K.tab_of, K.bit = [], [], [], [], {}, {}
    for q in range(Nn):
        K.tab_of[canon(words[q])] = q
        K.tab.append(words[q]); K.cone.append(0); K.pc.append(0); K.isg.append(False)
    ref = []
    vals = list(in_vals)
    for v in in_vals:
        c = canon(v)
        ref.append(-1 if c == 0 else K.tab_of[c])
    ng = 0
    for a, b, tt in gates:
        t = apply_tt(tt, vals[a], vals[b], mask)
        vals.append(t)
        c = canon(t)
        if c == 0:
            ref.append(-1); continue
        ca = K.cone[ref[a]] if ref[a] >= 0 else 0
        cb = K.cone[ref[b]] if ref[b] >= 0 else 0
        if c in K.tab_of:
            cid = K.tab_of[c]
            if K.isg[cid]:
                nc = ca | cb | (1 << K.bit[cid])
                if pc(nc) < K.pc[cid]:
                    K.cone[cid] = nc; K.pc[cid] = pc(nc)
            ref.append(cid); continue
        cid = len(K.tab)
        K.tab_of[c] = cid
        K.bit[cid] = ng; ng += 1
        nc = ca | cb | (1 << K.bit[cid])
        K.tab.append(c); K.cone.append(nc); K.pc.append(pc(nc)); K.isg.append(True)
        ref.append(cid)
    K.ng = ng
    return K


def find(K, C, bound=INF, maxg=2):
    """derivations of C (or ~C) from K's classes with cost < bound: dict g -> (cost, wires)
    (only improvements over `bound` and over the running best are recorded)."""
    mask = K.mask
    cc = C ^ mask if C & 1 else C
    res = {}
    best = bound
    if cc in K.tab_of:
        cid = K.tab_of[cc]
        if K.pc[cid] < best:
            res[0] = (K.pc[cid], (cid,)); best = K.pc[cid]
    M = len(K.tab)
    order = sorted(range(M), key=lambda i: K.pc[i])
    A = [K.tab[i] for i in order]; nA = [x ^ mask for x in A]
    P_ = [K.pc[i] for i in order]; CO = [K.cone[i] for i in order]
    if maxg >= 1:
        for x in range(M):
            if P_[x] + 1 >= best: break
            for y in range(x + 1, M):
                if P_[y] + 1 >= best: break
                ok = True
                for u in (A[x], nA[x]):
                    for v in (A[y], nA[y]):
                        m = u & v
                        r = C & m
                        if r and r != m: ok = False; break
                    if not ok: break
                if ok:
                    cost = pc(CO[x] | CO[y]) + 1
                    if cost < best:
                        best = cost; res[1] = (cost, (order[x], order[y]))
    if maxg >= 2:
        for x in range(M):
            if P_[x] + 2 >= best: break
            for y in range(x + 1, M):
                if P_[y] + 2 >= best: break
                cxy = CO[x] | CO[y]
                cells = [u & v for u, v in ((nA[x], nA[y]), (nA[x], A[y]), (A[x], nA[y]), (A[x], A[y]))]
                for z in range(y + 1, M):
                    if P_[z] + 2 >= best: break
                    cost = pc(cxy | CO[z]) + 2
                    if cost >= best: continue
                    az, nz = A[z], nA[z]
                    care = 0; val = 0; bad = False
                    for i in range(4):
                        cm = cells[i]
                        if not cm: continue
                        for t, zz in ((0, nz), (1, az)):
                            m = cm & zz
                            if not m: continue
                            r = C & m
                            bit = 1 << (2 * i + t)      # = 4*vx + 2*vy + vz
                            if r == 0: care |= bit
                            elif r == m: care |= bit; val |= bit
                            else: bad = True; break
                        if bad: break
                    if bad: continue
                    if ok3(care, val):
                        best = cost; res[2] = (cost, (order[x], order[y], order[z]))
    return res


def best_of(res):
    if not res: return None
    g = min(res, key=lambda g: res[g][0])
    return res[g][0], g, res[g][1]


# ---------------------------------------------------------------- population loading
def load_pop(n, w):
    fn = os.path.join(HERE, 'population', 'sorters_%d_%d.jsonl' % (n, w))
    out = []
    if os.path.exists(fn):
        for line in open(fn):
            d = json.loads(line)
            out.append((d.get('name', '?'), Circ(n * w, d['gates'], d['outputs'])))
    else:
        assert (n, w) == (3, 1)
        out = build_pop_3_1()
    return out


def build_pop_3_1():
    """(3,1) sorters: all valid comparator sequences (AND/OR) of length 3..5 on 3 wires, FA / counting"""
    pairs = [(0, 1), (0, 2), (1, 2)]
    seen = set()
    cands = []
    for L in (3, 4, 5):
        for seq in itertools.product(pairs, repeat=L):
            if P.check_network(list(seq), 3):
                cands.append(('net' + ''.join('%d%d' % s for s in seq), P.sorter_from_network(3, 1, list(seq))))
    cands.append(('fa', P.sorter_1bit_fa(3)))
    cands.append(('best', P.sorter_1bit_best(3)))
    cands.append(('counting', P.sorter_1bit_counting(3)))
    out = []
    for nm, c in cands:
        s = simplify(c)
        verify(s, 'sort', 3, 1)
        K = sorter_classes(s)
        key = frozenset(K.tab_of)
        if key in seen: continue
        seen.add(key)
        out.append((nm, s))
    return out


def check_target(n, w):
    return target_tables("check", n, w)[0]


def sorter_classes(c):
    words, mask = full_inputs(c.N)
    return build(c.gates, [words[p] for p in range(c.N)], c.N)


# ---------------------------------------------------------------- Q1
def templates(n, w, level):
    """restrictions of the low bit of every key: list of (name, [per-key ('c',v) | ('l',q,neg)])"""
    out = []
    for pat in itertools.product((0, 1), repeat=n):
        out.append(('const:' + ''.join(map(str, pat)), [('c', v) for v in pat]))
    if level == 0: return out
    for src, d in (('own', 0), ('next', 1), ('prev', -1)):
        for b in range(w):
            for neg in (0, 1):
                nm = '%s%d%s' % (src, b, '~' if neg else '')
                for asg in itertools.product(('l', 0, 1), repeat=n):
                    if 'l' not in asg: continue
                    t = []
                    ok = True
                    for i, a in enumerate(asg):
                        if a == 'l':
                            k = i + d
                            if not (0 <= k < n): ok = False; break
                            t.append(('l', k * w + b, neg))
                        else:
                            t.append(('c', a))
                    if ok:
                        out.append((nm + ':' + ''.join('L' if a == 'l' else str(a) for a in asg), t))
    return out


def restricted_class(c, n, w, templ):
    """c: sorter of n keys of w+1 bits.  Substitute the low bit of key i by templ[i]."""
    Nn = n * w
    words, mask = full_inputs(Nn)
    iv = []
    for i in range(n):
        for j in range(w + 1):
            if j < w: iv.append(words[i * w + j])
            else:
                t = templ[i]
                if t[0] == 'c': iv.append(mask if t[1] else 0)
                else: iv.append(words[t[1]] ^ (mask if t[2] else 0))
    return build(c.gates, iv, Nn)


def q1_one(args):
    idx, name, gates, outputs, n, w1, level = args
    w = w1 - 1
    c = Circ(n * w1, gates, outputs)
    C = check_target(n, w)
    S = len(gates)
    best = INF; rec = None; bc = INF; recc = None
    ts = templates(n, w, level)
    for nm, t in ts:
        K = restricted_class(c, n, w, t)
        res = find(K, C, best)
        b = best_of(res)
        if b and b[0] < best:
            best = b[0]; rec = (nm, b[1])
            if nm.startswith('const'): bc = best; recc = rec
    return dict(idx=idx, name=name, size=S, derived=best, gain=S - best, g=rec[1] if rec else None,
                restriction=rec[0] if rec else None, derived_const=bc, gain_const=S - bc,
                g_const=recc[1] if recc else None, restriction_const=recc[0] if recc else None,
                nrestr=len(ts))


def run_q1(cells, level, procs=2):
    import multiprocessing as mp
    for (n, w1) in cells:
        pop = load_pop(n, w1)
        jobs = [(i, nm, c.gates, c.outputs, n, w1, level) for i, (nm, c) in enumerate(pop)]
        with mp.get_context('fork').Pool(procs) as pool:
            rows = pool.map(q1_one, jobs, chunksize=1)
        with open(os.path.join(OUT, 'q1_%d_%d.jsonl' % (n, w1)), 'w') as f:
            for r in rows: f.write(json.dumps(r) + '\n')
        print('q1', n, w1, len(rows), 'max gain', max(r['gain'] for r in rows), flush=True)


# ---------------------------------------------------------------- Q2 / Q3
def target_T(n, w, perm, neg):
    N = n * w
    full = (1 << w) - 1
    T = 0
    for x in range(1 << N):
        ks = keyvals(x, n, w)
        k2 = [ks[perm[i]] ^ (full if (neg >> i) & 1 else 0) for i in range(n)]
        if k2 == sorted(k2): T |= 1 << x
    return T


TARGETS = {}


def q2_one(args):
    idx, name, gates, outputs, n, w = args
    c = Circ(n * w, gates, outputs)
    K = sorter_classes(c)
    S = len(gates)
    C0 = check_target(n, w)
    best = INF; rec = None
    for cT, (perm, neg) in TARGETS[(n, w)].items():
        b = best_of(find(K, cT, best))
        if b and b[0] < best:
            best = b[0]; rec = (perm, neg, b[1])
    bid = best_of(find(K, C0))
    return dict(idx=idx, name=name, size=S, derived=best if best < INF else None,
                gain=S - best if best < INF else None, g=rec[2] if rec else None,
                transform=[list(rec[0]), rec[1]] if rec else None,
                derived_id=bid[0] if bid else None, g_id=bid[1] if bid else None)


def run_q2(cells, procs=2):
    import multiprocessing as mp
    for (n, w) in cells:
        mask = (1 << (1 << (n * w))) - 1
        d = {}
        for perm in itertools.permutations(range(n)):
            for neg in range(1 << n):
                T = target_T(n, w, perm, neg)
                cT = T ^ mask if T & 1 else T
                d.setdefault(cT, (perm, neg))
        TARGETS[(n, w)] = d
        pop = load_pop(n, w)
        jobs = [(i, nm, c.gates, c.outputs, n, w) for i, (nm, c) in enumerate(pop)]
        with mp.get_context('fork').Pool(procs) as pool:
            rows = pool.map(q2_one, jobs, chunksize=1)
        with open(os.path.join(OUT, 'q2_%d_%d.jsonl' % (n, w)), 'w') as f:
            for r in rows: f.write(json.dumps(r) + '\n')
        print('q2', n, w, len(rows), 'ntargets', len(d), flush=True)


def q3_one(n, w, c):
    K = sorter_classes(c)
    mask = K.mask
    N = n * w

    def canon(t): return t ^ mask if t & 1 else t
    kv = [keyvals(x, n, w) for x in range(1 << N)]

    def table(pred):
        t = 0
        for x in range(1 << N):
            if pred(kv[x]): t |= 1 << x
        return t
    present = {}
    for i in range(n):
        for j in range(n):
            if i == j: continue
            cid = K.tab_of.get(canon(table(lambda ks: ks[i] <= ks[j])))
            present[(i, j)] = cid is not None and K.isg[cid]
    adjs = [present[(i, i + 1)] or present[(i + 1, i)] for i in range(n - 1)]
    cid = K.tab_of.get(canon(check_target(n, w)))
    chk = cid is not None and K.isg[cid]
    return dict(adj_all=all(adjs), adj_any=any(adjs), adj_count=sum(adjs), any_pair=any(present.values()),
                check=chk, size=len(c.gates))


def run_q3(cells):
    for (n, w) in cells:
        rows = []
        for nm, c in load_pop(n, w):
            r = q3_one(n, w, c); r['name'] = nm; rows.append(r)
        with open(os.path.join(OUT, 'q3_%d_%d.jsonl' % (n, w)), 'w') as f:
            for r in rows: f.write(json.dumps(r) + '\n')
        print('q3', n, w, len(rows), flush=True)


def parse_cells(args, default):
    return [tuple(int(v) for v in a.split(',')) for a in args] or default


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'q1':
        run_q1(parse_cells(sys.argv[2:], [(2, 2), (2, 3), (3, 2), (4, 2), (3, 3)]), int(os.environ.get('LEVEL', '1')))
    elif cmd == 'q2':
        run_q2(parse_cells(sys.argv[2:], [(2, 2), (2, 3), (3, 1), (3, 2), (4, 1)]))
    elif cmd == 'q3':
        run_q3(parse_cells(sys.argv[2:], [(2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1)]))
