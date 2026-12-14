"""Independent checker for straight-line (SL) families of Boolean functions (no import of kf.py / blockzero).
Family JSON: {n,w,gates:[[op4,a,b],...],outputs:[...]}; wire -1 = const 0, wires 0..V-1 = variables
(var i*w+j = bit j of key i, j=0 MSB), wire V+t = gate t.  op4=(f00,f01,f10,f11) indexed by (val a, val b).
Truth tables are python ints; assignment index a in [0,2^V): variable v is bit v of a (own convention).
usage: python3 verify_sl.py fam.json [--single]"""
import sys, json, itertools

def tables(c):
    n, w = c['n'], c['w']; V = n * w; S = 1 << V; FULL = (1 << S) - 1
    var = []
    for v in range(V):
        t = 0
        for a in range(S):
            if (a >> v) & 1: t |= 1 << a
        var.append(t)
    wires = list(var); ok = True
    for t, (op, a, b) in enumerate(c['gates']):
        if not (a < V + t and b < V + t and a >= -1 and b >= -1): ok = False   # (a) SL validity: earlier wires only
        A = 0 if a == -1 else wires[a]; B = 0 if b == -1 else wires[b]
        r = 0
        for (p, q), f in zip(((0, 0), (0, 1), (1, 0), (1, 1)), op):
            if f: r |= (A if p else A ^ FULL) & (B if q else B ^ FULL)
        wires.append(r)
    return V, S, FULL, var, wires, ok

def canon(t, S, FULL):          # class up to complement
    return min(t, t ^ FULL)

def count(tabs, free_tabs, S, FULL):
    triv = {0} | {canon(x, S, FULL) for x in free_tabs}
    return len({canon(t, S, FULL) for t in tabs} - triv)

def restrict(t, S, keep):       # keep: list of assignment indices (of original) ordered; result table over len(keep)
    r = 0
    for k, a in enumerate(keep):
        if (t >> a) & 1: r |= 1 << k
    return r

def restricted(c, fixed, var, wires, V):
    """fixed: {var: bit}. returns (tables of gates restricted, tables of free vars restricted, size, full)"""
    keep = [a for a in range(1 << V) if all(((a >> v) & 1) == b for v, b in fixed.items())]
    # re-index: kept assignments enumerate free vars in order => any consistent bijection is fine
    S2 = len(keep); F2 = (1 << S2) - 1
    gates = [restrict(t, 0, keep) for t in wires[V:]]
    free = [restrict(var[v], 0, keep) for v in range(V) if v not in fixed]
    return gates, free, S2, F2

def checks(c):
    V, S, FULL, var, wires, ok = tables(c); n, w = c['n'], c['w']
    gates = wires[V:]
    wireset = set(wires) | {0, FULL}
    # (b) sorter outputs: every position (i,j) is a wire (exact), also up to complement
    want = [0] * (n * w)
    for a in range(S):
        keys = sorted(sum(((a >> (i * w + j)) & 1) << (w - 1 - j) for j in range(w)) for i in range(n))
        for i, k in enumerate(keys):
            for j in range(w):
                if (k >> (w - 1 - j)) & 1: want[i * w + j] |= 1 << a
    exact = all(x in wireset for x in want)
    comp = all(x in wireset or (x ^ FULL) in wireset for x in want)
    # (c)
    N0 = count(gates, var, S, FULL)
    return dict(V=V, S=S, FULL=FULL, var=var, wires=wires, valid=ok, exact=exact, comp=comp, N=N0, want=want)

def keyloss(c, R, k, val):
    n, w, V = c['n'], c['w'], R['V']
    fixed = {k * w + j: (val >> (w - 1 - j)) & 1 for j in range(w)}
    g, f, S2, F2 = restricted(c, fixed, R['var'], R['wires'], V)
    return R['N'] - count(g, f, S2, F2)

def single(c, R):
    V = R['V']; out = []
    for v in range(V):
        for b in (0, 1):
            g, f, S2, F2 = restricted(c, {v: b}, R['var'], R['wires'], V)
            N1 = count(g, f, S2, F2)
            triv = {0} | {canon(x, S2, F2) for x in f}
            # outputs trivialised: positions whose (restricted) table is trivial now but whose original class was nontrivial
            trivial_before = {0} | {canon(x, R['S'], R['FULL']) for x in R['var']}
            pos = dist = 0; seen = set()
            for x in R['want']:
                if canon(x, R['S'], R['FULL']) in trivial_before: continue
                if canon(restrict(x, 0, [a for a in range(1 << V) if ((a >> v) & 1) == b]), S2, F2) in triv:
                    pos += 1; seen.add(canon(x, R['S'], R['FULL']))
            out.append((v, b, R['N'] - N1, pos, len(seen)))
    return out

if __name__ == '__main__':
    c = json.load(open(sys.argv[1])); n, w = c['n'], c['w']
    R = checks(c)
    print(f"{sys.argv[1]}: n={n} w={w} V={R['V']} gates={len(c['gates'])} SLvalid={R['valid']} sorter_exact={R['exact']} sorter_upto_compl={R['comp']} N={R['N']}")
    rows = {}
    for k in range(n):
        for val in (0, (1 << w) - 1):
            rows[(k, val)] = keyloss(c, R, k, val)
    print("loss per extreme key fixing (key,val):", {f"k{k}:={val:0{w}b}": l for (k, val), l in rows.items()}, " 2w =", 2 * w)
    if '--all' in sys.argv:
        print("all key values:", {(k, val): keyloss(c, R, k, val) for k in range(n) for val in range(1 << w)})
    if '--single' in sys.argv:
        s = single(c, R)
        ls = [x[2] for x in s]
        print(f"single-var fixing: min loss={min(ls)} max loss={max(ls)}; max trivialised positions={max(x[3] for x in s)}")
        print("max (loss - #trivialised positions):", max(x[2] - x[3] for x in s), " max (loss - #distinct trivialised classes):", max(x[2] - x[4] for x in s))
        for x in s: print("  var %d:=%d loss=%d trivpos=%d trivcls=%d" % x)
