"""semk: semantic kill'(c) = N(S) - M_c.  M_c = min #classes of an SL subfamily of S|Z(0,c) containing the
residual (w-1)-bit sorter outputs.  cone_c (upper bound on M_c) by reverse-delete over derivable image classes;
exact M_c by MaxSAT (pysat RC2) with lazy loop (well-foundedness) nogoods.
Family format: kf circuit dict (n,w,gates,outputs).  Image classes up to complement, trivial = const / free literal."""
import sys, os, random, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from strat5_lib import *

class Img:
    def __init__(s, F, c, j=0):
        """F: strat5_lib.Fam; c: constant for layer j of all keys (j=0: tops)."""
        s.F = F; s.j = j; fixed = {i * F.w + j: c for i in range(F.n)}; s.fixed = fixed
        sel = kf.restrict_mask(F.n, F.w, fixed); s.sel = sel
        m = int(sel.sum())
        free = [F.cols[v][sel] for v in range(F.V) if v not in fixed]
        tr = kf.trivset(free); tr.add(kf.norm(np.zeros(m, dtype=np.uint8)))
        s.tr = tr; ids = {}; s.cls = {}      # wire -> class id (None if trivial)
        for wi in range(len(F.cols)):
            k = kf.norm(F.cols[wi][sel])
            if k in tr: s.cls[wi] = None
            else: s.cls[wi] = ids.setdefault(k, len(ids))
        s.ncls = len(ids)
        s.opts = {y: set() for y in range(s.ncls)}      # y -> set of frozenset(input classes) (nontrivial inputs only)
        for g, (op, a, b) in F.gate.items():
            y = s.cls[g]
            if y is None: continue
            ins = frozenset(x for x in (s.cls.get(a) if a >= 0 else None, s.cls.get(b) if b >= 0 else None) if x is not None)
            if y in ins: continue
            s.opts[y].add(ins)
        s.outs = sorted({s.cls[F.c['outputs'][i * F.w + jj]] for i in range(F.n) for jj in range(F.w) if jj != j} - {None})
        s.kill = F.N - ids.__len__()
        lay = set(fixed); zero = kf.norm(np.zeros(m, dtype=np.uint8))
        s.RC = {r for r in F.reps if any(x in lay for x in F.gate[r][1:]) or kf.norm(F.cols[r][sel]) == zero}  # R_j u C_j(c)          # syntactic: N - #nontrivial distinct image classes
        s.derivable = s.lfp(set(range(s.ncls)))

    def lfp(s, allowed):
        got = set(); ch = True
        while ch:
            ch = False
            for y in allowed:
                if y in got: continue
                if any(all(x in got for x in o) for o in s.opts[y]): got.add(y); ch = True
        return got

    def valid(s, C):
        return set(s.outs) <= s.lfp(C)

    def cone(s, restarts=20, seed=0):
        """upper bound: reverse-delete from the set of classes actually needed; returns (size, set)."""
        rnd = random.Random(seed); best = None
        # restrict to classes backward-reachable from outputs through any option
        reach = set(); st = list(s.outs)
        while st:
            y = st.pop()
            if y in reach: continue
            reach.add(y)
            for o in s.opts[y]: st.extend(o)
        for r in range(restarts):
            C = set(reach)
            order = [y for y in C if y not in s.outs]
            if r == 0: order.sort(key=lambda y: -len(s.opts[y]))
            else: rnd.shuffle(order)
            for y in order:
                C.discard(y)
                if not s.valid_fast(C): C.add(y)
            # prune: classes not needed by any chosen derivation
            C = s.trim(C)
            if best is None or len(C) < len(best): best = C
        return len(best), best

    def valid_fast(s, C):
        return s.valid(C)

    def trim(s, C):
        # keep only classes used in one concrete derivation (least-fixed-point order, first option)
        got = []; gs = set(); how = {}
        ch = True
        while ch:
            ch = False
            for y in C:
                if y in gs: continue
                for o in s.opts[y]:
                    if all(x in gs for x in o): gs.add(y); how[y] = o; ch = True; break
        need = set(); st = list(s.outs)
        while st:
            y = st.pop()
            if y in need: continue
            need.add(y); st.extend(how[y])
        return need

    def exact(s, tmax=100, ub=None):
        """exact minimum via RC2 with lazy loop nogoods; returns (M or None, optimal?)"""
        from pysat.formula import WCNF
        from pysat.examples.rc2 import RC2
        t0 = time.time()
        reach = set(); st = list(s.outs)
        while st:
            y = st.pop()
            if y in reach: continue
            reach.add(y)
            for o in s.opts[y]: st.extend(o)
        ys = sorted(reach); v = {y: i + 1 for i, y in enumerate(ys)}; nv = len(ys)
        w = WCNF(); optvar = {}
        for y in ys:
            if y in s.outs: w.append([v[y]])
            w.append([-v[y]], weight=1)
            ors = []
            for o in s.opts[y]:
                o = frozenset(o)
                if not o: ors = None; break
                nv += 1; optvar[(y, o)] = nv; ors.append(nv)
                for x in o: w.append([-nv, v[x]])
            if ors is None: continue
            w.append([-v[y]] + ors)
        cuts = []
        while True:
            if time.time() - t0 > tmax: return None, False
            r = RC2(w)
            m = r.compute()
            if m is None: return None, False
            C = {y for y in ys if m[v[y] - 1] > 0}; r.delete()
            got = s.lfp(C)
            bad = C - got
            if not bad and set(s.outs) <= got: return len(C), True
            # loop nogood for unfounded set U=bad: if any y in U selected, some option of U-member with no input in U must be used
            U = bad
            ext = []
            for y in U:
                for o in s.opts[y]:
                    if not (set(o) & U):
                        nv += 1
                        for x in o: w.append([-nv, v[x]])
                        ext.append(nv)
            for y in U: w.append([-v[y]] + ext)
