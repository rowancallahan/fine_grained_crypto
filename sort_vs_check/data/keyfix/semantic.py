"""SEMANTIC kill: kill'(rho) = N(S) - M_dce(rho).  usage: python3 semantic.py fam.json [...]  (see SEMANTIC.md)
rho = key k := 0^w / 1^w.  Image family S|rho: gates in construction order, restricted tables, classes up to complement.
Targets = residual (n-1)-key sorter outputs (as functions of the free vars).  M_dce = |classes kept| after
 (a) DCE: backward cone from targets, each needed class derived by its FIRST gate whose restricted class is it;
 (b) greedy: drop any kept class (non-target) while every target stays derivable from kept classes + trivial ones."""
import sys, json
sys.path.insert(0, __import__('os').path.dirname(__file__) or '.')
from verify_sl import tables, restricted, canon, count

def analyse(c, R, k, val):
    n, w, V = c['n'], c['w'], R['V']
    fixed = {k*w+j: (val >> (w-1-j)) & 1 for j in range(w)}
    g, f, S2, F2 = restricted(c, fixed, R['var'], R['wires'], V)
    keep = [a for a in range(1 << V) if all(((a >> v) & 1) == b for v, b in fixed.items())]
    triv = {0} | {canon(x, S2, F2) for x in f}
    N1 = count(g, f, S2, F2)
    # targets: sorted other n-1 keys
    tg = [0]*((n-1)*w)
    for idx, a in enumerate(keep):
        ks = sorted(sum(((a >> (i*w+j)) & 1) << (w-1-j) for j in range(w)) for i in range(n) if i != k)
        for i, kv in enumerate(ks):
            for j in range(w):
                if (kv >> (w-1-j)) & 1: tg[i*w+j] |= 1 << idx
    targets = {canon(t, S2, F2) for t in tg} - triv
    # wires of image: vars (free: trivial), const, gates.  cls(wire)
    cl = []   # class of each wire index (V+t for gates); trivial vars -> trivial anyway (fixed vars are const)
    V_ = V
    wcls = []
    for v in range(V):
        if v in fixed: wcls.append(0)
        else: wcls.append(canon(R['var'][v] and f[[u for u in range(V) if u not in fixed].index(v)], S2, F2))
    for t, (op, a, b) in enumerate(c['gates']): wcls.append(canon(g[t], S2, F2))
    def cw(x): return 0 if x == -1 else wcls[x]
    # derivation list per nontrivial class: list of (inputs classes) over gates in order
    der = {}
    for t, (op, a, b) in enumerate(c['gates']):
        cc = wcls[V+t]
        if cc in triv: continue
        der.setdefault(cc, []).append((cw(a), cw(b)))
    missing = targets - set(der)
    assert not missing, "targets not wires of image"
    # (a) DCE with first derivation
    need = set(); st = list(targets)
    while st:
        x = st.pop()
        if x in need or x in triv: continue
        need.add(x)
        for y in der[x][0]: st.append(y)
    M_dce = len(need)
    # (b) greedy removal with free choice of derivation (closure over kept set, gate order)
    def ok(K):
        avail = set(triv)
        # fixpoint in gate order: single pass suffices because inputs of a gate are earlier wires
        for t, (op, a, b) in enumerate(c['gates']):
            cc = wcls[V+t]
            if cc in K and cc not in avail and cw(a) in avail and cw(b) in avail: avail.add(cc)
        return targets <= avail
    K = set(need)
    assert ok(K)
    for x in sorted(K, key=lambda x: -len(der[x])):   # try removal; order: many derivations first
        if x in targets: continue
        K.discard(x)
        if not ok(K): K.add(x)
    M_greedy = len(K)
    return dict(N=R['N'], N1=N1, kill=R['N']-N1, M_dce=M_dce, M_gr=M_greedy,
                kdce=R['N']-M_dce, kgr=R['N']-M_greedy, ntg=len(targets))

def run(path):
    c = json.load(open(path)); n, w = c['n'], c['w']
    from verify_sl import checks
    R = checks(c)
    assert R['valid'] and (R['exact'] or R['comp']), path
    rows = {}
    for k in range(n):
        for val in (0, (1 << w)-1):
            rows[(k, val)] = analyse(c, R, k, val)
    return n, w, R['N'], rows

if __name__ == '__main__':
    for p in sys.argv[1:]:
        n, w, N, rows = run(p)
        print(f"{p}: n={n} w={w} N={N} 2w={2*w} 4w-2={4*w-2}")
        for (k, val), r in rows.items():
            print(f"  k{k}:={val:0{w}b} kill={r['kill']} kill'_dce={r['kdce']} kill'_greedy={r['kgr']} (N(S|rho)={r['N1']}, M_dce={r['M_dce']}, M_gr={r['M_gr']})")
