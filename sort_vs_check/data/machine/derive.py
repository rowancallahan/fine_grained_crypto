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


# ---------------------------------------------------------------- report
import statistics


def _load(kind, n, w):
    fn = os.path.join(OUT, '%s_%d_%d.jsonl' % (kind, n, w))
    return [json.loads(l) for l in open(fn)] if os.path.exists(fn) else []


def _mm(xs):
    xs = sorted(xs)
    return '%d / %s / %d' % (xs[0], ('%g' % statistics.median(xs)), xs[-1])


CHECK_REF = {(1, 2): '1', (2, 2): '5', (2, 3): '9', (3, 1): '3', (4, 1): '5', (3, 2): '8..10'}


SUMMARY = '''## Summary

1. Q1: for every sorter in every population the derived checker beats the conjectured gain 4(n-1)+1 (5/9/13): min gain 8 (2,2), 13 (2,3), 24 (3,2), 30 (4,2), 27 (3,3) (smallest sorters: 9, 18, 27, 45, 54 gates; their gains 8, 13, 24, 30..36, 27..39). Nothing refutes LowLevel, but the populations are far from optimal (SORT(3,2) in [12,27], SORT(4,2) in [17,45]), so large gains say little about tightness.
2. Derived checkers reach the exact CHECK value for the 1-bit targets (K(2,1)=1, K(3,1)=3, K(4,1)=5 for some sorters; K(2,2)=5) but the median is far above (K(4,1): median 10, K(3,2): min 11 vs <=9): the cone left after the restriction is mostly not minimal; 2-gate patches (g=2) dominate for n >= 3. Constants alone suffice for (2,2); "low := high bit of the same/next/previous key" (own/next/prev, with constants elsewhere) beats all-constant patterns in 5/9 (2,3), 41/94 (3,2), 787/835 (4,2), 58/86 (3,3) sorters, and is the only option in 43 of the (4,2) sorters.
3. Q2: g <= 2 gives gain >= 1 for every sorter of (2,2), (2,3), (3,1) (min gains 2, 8, 3; smallest sorters 9/18/6 gates give 2/9/3) and 81/94 of (3,2); for (4,1) only 5/63 (gain 5 for 10-gate sorters = exactly CHECK(4,1)). The SAT extension (g = 3,4) raises this to 90/94 and 54/63; no sorter was found with gain <= 0, the remaining 4 + 9 are undecided at that budget (not refuted).
4. Q3: the check function is a gate wire only for (2,k) sorters (9/10, 9/9; not in the 9-gate (2,2) sorter) and in 1 sorter each of (3,2), (3,3); never for (3,1), (4,1), (4,2), (5,1). A wire [key_i <= key_j] for some adjacent pair is present in 62/94 (3,2), 446/835 (4,2), 63/86 (3,3) sorters but in only 1 sorter of (4,1) and of (5,1) and none of (3,1); it is absent from the smallest sorters of (2,2), (3,1), (3,2), (4,1), (4,2) (9/6/27/10/45 gates) and present in the smallest of (2,3), (3,3). All adjacent pairs at once: 1 sorter per cell for n >= 3.
5. Consistency: all exact values/bounds satisfy SORT(n,w+1) >= CHECK(n,w) + 4(n-1) + 1; tight cases SORT(3,2) = 12 and SORT(2,4) = 14 are allowed; SORT(4,2) = 17 (needs >= 18) or SORT(5,2) in {22,23} (needs >= 24) would refute it, as would SORT(3,3) = 18 with CHECK(3,2) = 10 and SORT(6,2) = 27 with CHECK(6,1) >= 7.
'''

CONSISTENCY = '''
## Consistency with LowLevel (SORT(n,w+1) >= CHECK(n,w) + 4(n-1) + 1)

Known values / bounds (bounds.json, task statement): CHECK(2,k)=1,5,9 (k=1,2,3), CHECK(3,1)=3, CHECK(4,1)=5, CHECK(5,1)=7, CHECK(3,2)<=9
(bounds.json: [8,10]); SORT(2,2)=9, SORT(3,1)=6, SORT(4,1)=10, SORT(2,3) in [11,18], SORT(2,4) in [14,25], SORT(3,2) in [12,27],
SORT(3,3) in [18,54], SORT(4,2) in [17,45], SORT(5,2) in [22,81].

| (n,w) | needs SORT(n,w+1) >= | known SORT range | status |
|---|---|---|---|
| (2,1) | 1+5 = 6 | 9 (exact) | holds, slack 3 |
| (2,2) | 5+5 = 10 | [11,18] | holds for every value in range (slack >= 1) |
| (2,3) | 9+5 = 14 | [14,25] | holds, tight at the lower bound: SORT(2,4)=14 is allowed, 13 impossible |
| (3,1) | 3+9 = 12 | [12,27] | holds, tight at the lower bound: SORT(3,2)=12 is allowed (=> LowLevel would be exactly tight) |
| (3,2) | CHECK(3,2)+9 <= 18 | [18,54] | holds (lower bound 18 already meets 9+9); refuted only if CHECK(3,2)=10 (bounds.json upper bound 10, task says <=9) and SORT(3,3)=18 |
| (4,1) | 5+13 = 18 | [17,45] | NOT implied by the lower bound: SORT(4,2)=17 refutes; 18 or more is consistent |
| (5,1) | 7+17 = 24 | [22,81] | SORT(5,2) in {22,23} would refute |
| (6,1) | CHECK(6,1)+21 in [26,30] | [27,108] | SORT(6,2)=27 with CHECK(6,1)>=7 would refute |
| (4,2) | CHECK(4,2)+13 in [20,30] | SORT(4,3) in [25,90] | refuted by SORT(4,3) <= 29 together with large CHECK(4,2) (e.g. SORT(4,3) = 25..29 and CHECK(4,2) >= SORT(4,3)-12) |
| (3,3) | CHECK(3,3)+9 in [17,28] | SORT(3,4) in [24,75] | refuted by SORT(3,4) <= 27 with CHECK(3,3) > SORT(3,4)-9 |

All known exact values and bounds are consistent with LowLevel; the data that can refute it are SORT(4,2)=17, SORT(5,2) in {22,23}, and the
cells where the sorting lower bounds (2nk+n-3 or nk+2n-3) fall below CHECK(n,w)+4n-3, i.e. all k=1 with n >= 4.
Since CHECK(n,1) = 2n-3 for n <= 5 the k=1 instance of LowLevel reads SORT(n,2) >= 6n-6, while the proved lower bound is 5n-3.
'''


def report():
    L = []
    A = L.append
    A('# derive.md: checkers derived from sorters (cone + <= 2 extra gates)\n')
    A('Generated by `python derive.py report` from `derive/*.jsonl`. Method: see the docstring of `derive.py`.\n')
    A('Derivation of a target T (check function or its complement) from the wires of S (or of a restricted S|rho): '
      'T = a wire (g=0), f(wire,wire) (g=1) or f2(f1(wire,wire),wire) (g=2); cost = number of distinct gate '
      'classes {f,~f} in the union of the fan-in cones + g (wires equal up to complement merged, constants dropped, '
      'negations free). derived = cheapest over all restrictions tried, gain = |S| - derived. Conjectured gain '
      '(LowLevel) = 4(n-1)+1 = 5, 9, 13 for n = 2, 3, 4. "min / median / max" over the population of verified simplified sorters.\n')
    A(SUMMARY)
    A('## Q1: low bit of every key restricted (S of n keys x (w+1) bits -> checker of n keys x w bits)\n')
    A('Restriction family (`LEVEL=1`): all 2^n constant patterns for the low bits; and for each source in '
      '{own key, next key, previous key}, each bit b of the w kept bits, each sign, and each assignment in {literal, 0, 1}^n '
      '(at least one literal; missing neighbour not allowed): low_i := +-x[src(i)][b] or a constant.\n')
    A('| cell S -> K | pop | conj. gain | |S| min/med/max | derived min/med/max | gain min/med/max | gain(const only) min/med/max | #gain<conj | #nonconst restriction strictly better | g (0/1/2) |')
    A('|---|---|---|---|---|---|---|---|---|---|')
    conj = {2: 5, 3: 9, 4: 13}
    for (n, w1) in [(2, 2), (2, 3), (3, 2), (4, 2), (3, 3)]:
        R = _load('q1', n, w1)
        if not R: continue
        g = [0, 0, 0]
        for r in R: g[r['g']] += 1
        A('| (%d,%d) -> K(%d,%d) | %d | %d | %s | %s | %s | %s | %d | %d | %d/%d/%d |' % (
            n, w1, n, w1 - 1, len(R), conj[n], _mm([r['size'] for r in R]), _mm([r['derived'] for r in R]),
            _mm([r['gain'] for r in R]), (_mm([r['gain_const'] for r in R if r['derived_const'] < INF]) + ' (%d none)' % sum(r['derived_const'] >= INF for r in R)),
            sum(r['gain'] < conj[n] for r in R), sum(r['derived'] < r['derived_const'] for r in R), g[0], g[1], g[2]))
    A('\nSmallest sorters per cell (by |S|; ties by derived):\n')
    A('| cell | name | |S| | derived | gain | g | best restriction | const-only derived |')
    A('|---|---|---|---|---|---|---|---|')
    for (n, w1) in [(2, 2), (2, 3), (3, 2), (4, 2), (3, 3)]:
        R = sorted(_load('q1', n, w1), key=lambda r: (r['size'], r['derived']))
        for r in R[:4]:
            A('| (%d,%d) | %s | %d | %d | %d | %d | %s | %d |' % (n, w1, r['name'], r['size'], r['derived'], r['gain'], r['g'], r['restriction'], r['derived_const']))
    A('\nWorst (smallest-gain) sorter per cell:\n')
    A('| cell | name | |S| | derived | gain | g | restriction |')
    A('|---|---|---|---|---|---|---|')
    for (n, w1) in [(2, 2), (2, 3), (3, 2), (4, 2), (3, 3)]:
        R = sorted(_load('q1', n, w1), key=lambda r: (r['gain'], r['size']))
        if R:
            r = R[0]
            A('| (%d,%d) | %s | %d | %d | %d | %d | %s |' % (n, w1, r['name'], r['size'], r['derived'], r['gain'], r['g'], r['restriction']))
    A('\nRestriction types achieving the best derived cost (count of sorters): ')
    for (n, w1) in [(2, 2), (2, 3), (3, 2), (4, 2), (3, 3)]:
        R = _load('q1', n, w1)
        if not R: continue
        cnt = {}
        for r in R:
            k = r['restriction'].split(':')[0].rstrip('~') if not r['restriction'].startswith('const') else 'const'
            cnt[k] = cnt.get(k, 0) + 1
        A('\n- (%d,%d): %s' % (n, w1, ', '.join('%s %d' % kv for kv in sorted(cnt.items(), key=lambda kv: -kv[1]))))
    A('\n## Q2: same width (S of n keys x w bits -> checker of n keys x w bits)\n')
    A('Wires of S only (no restriction possible without changing the problem); target = check function composed with an '
      'input relabelling: key permutation x per-key complement (all n! 2^n variants, de-duplicated), i.e. we ask whether '
      'sortedness of some relabelled/complemented key vector is a cheap function of S wires. Cost as above.\n')
    A('| cell | pop | |S| min/med/max | derived min/med/max | gain min/med/max | #gain>=1 | #none found (g<=2) | identity target only: #found, gain min/med/max | exact CHECK |')
    A('|---|---|---|---|---|---|---|---|---|')
    for (n, w) in [(2, 2), (2, 3), (3, 1), (3, 2), (4, 1)]:
        R = _load('q2', n, w)
        if not R: continue
        F = [r for r in R if r['derived'] is not None]
        Fi = [r for r in R if r['derived_id'] is not None]
        A('| (%d,%d) | %d | %s | %s | %s | %d | %d | %s | %s |' % (
            n, w, len(R), _mm([r['size'] for r in R]), _mm([r['derived'] for r in F]) if F else '-',
            _mm([r['gain'] for r in F]) if F else '-', sum(1 for r in F if r['gain'] >= 1), len(R) - len(F),
            ('%d, ' % len(Fi) + _mm([r['size'] - r['derived_id'] for r in Fi])) if Fi else '0',
            CHECK_REF.get((n, w), '?')))
    A('\nQ2 extension for sorters with no derivation at g<=2: SAT search for g=3,4 extra gates over wires with cone cost <= |S|-1-g '
      '(g=3: all relabellings for (3,2); identity target only for (4,1); g=4: identity target only). A hit means gain >= 1 is achieved.\n')
    for (n, w) in [(3, 2), (4, 1)]:
        X = _load('q2x', n, w)
        if X:
            A('- (%d,%d): %d sorters had no g<=2 derivation; SAT found gain>=1 for %d, none for %d (inconclusive, not a refutation); found gains: %s' % (
                n, w, len(X), sum(1 for r in X if r['found']), sum(1 for r in X if not r['found']),
                sorted(r['found']['gain'] for r in X if r['found'])))
    A('\nSmallest sorters, Q2:\n')
    A('| cell | name | |S| | derived | gain | g | transform (perm, complement mask) |')
    A('|---|---|---|---|---|---|---|')
    for (n, w) in [(2, 2), (2, 3), (3, 1), (3, 2), (4, 1)]:
        R = sorted(_load('q2', n, w), key=lambda r: r['size'])
        for r in R[:3]:
            A('| (%d,%d) | %s | %d | %s | %s | %s | %s |' % (n, w, r['name'], r['size'], r['derived'], r['gain'], r['g'], r['transform']))
    A('\n## Q3: is a comparison wire / the check function a wire of S?\n')
    A('Presence = a gate wire (not an input) equal up to complement to [key_i <= key_j]. adj = some pair (i,i+1) in either direction; '
      'all-adj = every adjacent pair; any = any ordered pair; check = the full check function.\n')
    A('| cell | pop | |S| min | #adj (any adjacent pair) | #all adjacent pairs | #any pair | #check fn |')
    A('|---|---|---|---|---|---|---|')
    for (n, w) in [(2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1)]:
        R = _load('q3', n, w)
        if not R: continue
        A('| (%d,%d) | %d | %d | %d | %d | %d | %d |' % (n, w, len(R), min(r['size'] for r in R), sum(r['adj_any'] for r in R),
                                                      sum(r['adj_all'] for r in R), sum(r['any_pair'] for r in R), sum(r['check'] for r in R)))
    A('\n(smallest sorters of each cell: ' + '; '.join(
        '(%d,%d) %s' % (n, w, ['size %d adj=%d/%d check=%s' % (r['size'], r['adj_count'], n - 1, r['check'])
                               for r in sorted(_load('q3', n, w), key=lambda r: r['size'])[:2]])
        for (n, w) in [(2, 2), (2, 3), (3, 1), (3, 2), (4, 1)] if _load('q3', n, w)) + ')\n')
    A(CONSISTENCY)
    open(os.path.join(HERE, 'derive.md'), 'w').write('\n'.join(L) + '\n')


# ---------------------------------------------------------------- Q2 extension: g = 3, 4 by SAT
def sat_extra(K, Ctab, size, g, timeout=None):
    """Is Ctab (or complement) a function of <= g extra gates over wires whose total cone cost
    stays <= size-1-g?  wires are restricted to pc <= size-1-g.  Returns (cost, g) or None.
    (heuristic w.r.t. the cone: the solver's wire choice is not cost-aware; cost verified after.)"""
    import exact
    N = K.Nn
    cap = size - 1 - g
    W = [i for i in range(len(K.tab)) if K.pc[i] <= cap]
    rows = []
    for x in range(1 << N):
        v = 0
        for b, i in enumerate(W):
            if (K.tab[i] >> x) & 1: v |= 1 << b
        rows.append(v)
    T = [[(Ctab >> x) & 1 for x in range(1 << N)]]
    r = exact.synth(len(W), rows, T, g, timeout)
    if r[0] != 'SAT': return None
    gates = r[1]
    used = set()
    for a, b, _ in gates:
        for u in (a, b):
            if u < len(W): used.add(W[u])
    cone = 0
    for u in used: cone |= K.cone[u]
    cost = pc(cone) + g
    return (cost, g) if cost <= size - 1 else None


def q2x_one(args):
    idx, name, gates, outputs, n, w, gmax = args
    c = Circ(n * w, gates, outputs)
    K = sorter_classes(c)
    S = len(gates)
    out = dict(idx=idx, name=name, size=S, found=None)
    for g in range(3, gmax + 1):
        targets = TARGETS[(n, w)]
        items = list(targets.items()) if (g == 3 and not os.environ.get('IDONLY')) else [(t, v) for t, v in targets.items() if v[0] == tuple(range(n)) and v[1] == 0]
        for cT, (perm, neg) in items:
            r = sat_extra(K, cT, S, g)
            if r:
                out['found'] = dict(cost=r[0], g=g, perm=list(perm), neg=neg, gain=S - r[0]); return out
    return out


def run_q2x(cells, gmax=4, procs=2):
    import multiprocessing as mp
    for (n, w) in cells:
        mask = (1 << (1 << (n * w))) - 1
        d = {}
        for perm in itertools.permutations(range(n)):
            for neg in range(1 << n):
                T = target_T(n, w, perm, neg)
                d.setdefault(T ^ mask if T & 1 else T, (perm, neg))
        TARGETS[(n, w)] = d
        pop = load_pop(n, w)
        base = _load('q2', n, w)
        jobs = [(i, nm, c.gates, c.outputs, n, w, gmax) for i, (nm, c) in enumerate(pop) if base[i]['derived'] is None]
        with mp.get_context('fork').Pool(procs) as pool:
            rows = pool.map(q2x_one, jobs, chunksize=1)
        with open(os.path.join(OUT, 'q2x_%d_%d.jsonl' % (n, w)), 'w') as f:
            for r in rows: f.write(json.dumps(r) + '\n')
        print('q2x', n, w, len(rows), 'found', sum(1 for r in rows if r['found']), flush=True)


def parse_cells(args, default):
    return [tuple(int(v) for v in a.split(',')) for a in args] or default


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'q1':
        run_q1(parse_cells(sys.argv[2:], [(2, 2), (2, 3), (3, 2), (4, 2), (3, 3)]), int(os.environ.get('LEVEL', '1')))
    elif cmd == 'q2':
        run_q2(parse_cells(sys.argv[2:], [(2, 2), (2, 3), (3, 1), (3, 2), (4, 1)]))
    elif cmd == 'q2x':
        run_q2x(parse_cells(sys.argv[2:], [(3, 2), (4, 1)]))
    elif cmd == 'report':
        report()
    elif cmd == 'q3':
        run_q3(parse_cells(sys.argv[2:], [(2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1)]))
