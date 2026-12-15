"""Task 3: adversarial XOR-masked rewrites of the 275 families; top-layer kill and open-case occurrence.
mask_readers: replace readers of a top variable t by readers of m = t xor v (v a wire not depending on t, defined earlier),
compensating exactly inside the reader (function-preserving, so the circuit still sorts)."""
import sys, random, time, collections, json
import numpy as np
import thin_lib as TL
from thin_lib import norm
import thin_run1 as R1

def opf(op, ta, sb): return op[2 * ta + sb]
def tbl(fn): return tuple(fn(a, b) for a in (0, 1) for b in (0, 1))

def mask_readers(w, gates, tv, v, rng, p_reader=0.7, force=False):
    """gates: list (a,b,op) with wires <V inputs, V+k gates.  tv: variable index (input) to mask by wire v (input idx or old gate idx V+k0, must be < first masked reader).
    Returns new gate list, or None if nothing done."""
    V = 2 * w
    readers = [k for k, (a, b, op) in enumerate(gates) if (a == tv or b == tv) and not (a == tv and b == tv)]
    sel = [k for k in readers if rng.random() < p_reader] or ([rng.choice(readers)] if readers else [])
    if not sel: return None
    first = min(sel)
    if v >= V and v - V >= first: return None
    new = []; mp = {}   # old gate idx -> new wire idx
    def W(x): return x if x < V else mp[x - V]
    mwire = None
    def emit(a, b, op): new.append((a, b, op)); return V + len(new) - 1
    for k, (a, b, op) in enumerate(gates):
        if k not in sel:
            mp[k] = emit(W(a), W(b), op); continue
        if mwire is None: mwire = emit(tv, W(v), tbl(lambda x, y: x ^ y))
        if a == tv: s = b; f = lambda t, sv, op=op: opf(op, t, sv)
        else: s = a; f = lambda t, sv, op=op: opf(op, sv, t)
        s = W(s); vv = W(v)
        P0 = lambda sv: f(0, sv); P1 = lambda sv: f(1, sv)
        e = (P0(0) ^ P1(0), P0(1) ^ P1(1))
        if e == (0, 0): mp[k] = emit(s, s, tbl(lambda x, y: P0(x)))
        elif e == (1, 1):
            X1 = emit(s, mwire, tbl(lambda sv, m: P0(sv) ^ m))
            mp[k] = emit(X1, vv, tbl(lambda x, y: x ^ y))
        else:
            sel_s = (lambda sv: sv) if e == (0, 1) else (lambda sv: 1 - sv)
            A = emit(s, mwire, tbl(lambda sv, m: sel_s(sv) & m))
            B = emit(s, vv, tbl(lambda sv, y: (sel_s(sv) & y) ^ P0(sv)))
            mp[k] = emit(A, B, tbl(lambda x, y: x ^ y))
    return new

def wires_indep(tt, cols, tv, upto_gate):
    """candidate v wires: inputs other than the two top vars, and earlier gates independent of tv"""
    V = tt.V; w = tt.w
    c = [v for v in range(V) if v not in (0, w)]
    for k in range(min(upto_gate, len(cols) - V)):
        if not tt.dep(cols[V + k], tv) and not tt.triv(cols[V + k]): c.append(V + k)
    return c

def kill_top(tt, gates):
    F = TL.evaluate(tt.ctx, gates)[tt.V:]
    N, Np, dead = TL.peel_kill(tt, F, [0, tt.w])
    return N, N - Np

if __name__ == '__main__':
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 420
    reps = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = random.Random(seed); t0 = time.time()
    fams = TL.build_fams(); tts = {}
    stat = collections.defaultdict(collections.Counter); minrec = {}; nopen = collections.Counter(); built = collections.Counter(); open_kill = collections.defaultdict(collections.Counter)
    order = list(range(len(fams))); rng.shuffle(order)
    for rep in range(reps):
        for fi in order:
            f = fams[fi]; w = f['w']
            if time.time() - t0 > budget: break
            tt = tts.setdefault(w, TL.T(w)); V = 2 * w
            gates = TL.gl(f)
            # 1-3 successive masking rounds, on x and/or y
            for rnd in range(rng.choice((1, 2, 3))):
                tv = rng.choice((0, w))
                cols = TL.evaluate(tt.ctx, gates)
                readers = [k for k, (a, b, op) in enumerate(gates) if a == tv or b == tv]
                if not readers: continue
                first = min(readers)
                cand = wires_indep(tt, cols, tv, first)
                if not cand: continue
                g2 = mask_readers(w, gates, tv, rng.choice(cand), rng)
                if g2 is None: continue
                gates = g2
            try:
                cols = TL.evaluate(tt.ctx, gates); outs = TL.find_outputs(tt.ctx, cols)
            except Exception: continue
            if any(o is None for o in outs): continue   # (should not happen)
            built[w] += 1
            if len(gates) > 120: continue
            N, k = kill_top(tt, gates)
            stat[w][k] += 1
            if w == 2:
                r = R1.analyze(w, gates, tt)
                n3m = [p for p in r['premises'] if p['K'] == 3 and p['masked']]
                if n3m: nopen[w] += 1; open_kill[w][k] += 1
            if k < 5: minrec[(w, k)] = (f['name'], gates)
    print('built', dict(built))
    for w in sorted(stat): print('w', w, 'top-kill histogram', sorted(stat[w].items()))
    print('open-case (|K|=3 & masked) rewrites at w=2:', nopen[2], 'kill histogram of those', sorted(open_kill[2].items()))
    print('kill<5 found:', list(minrec.keys()))
