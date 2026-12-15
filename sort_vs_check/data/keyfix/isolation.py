"""ISOLATION kill.  iota_{k,0}: top bit of key k := 0, top bits of all other keys := 1  (n vars fixed);
dual iota_{k,1}: top of k := 1, others := 0.  Residual target = (n-1)-key (w-1)-bit sorter of the OTHER keys' low bits.
kill = N(S) - N(S|iota)  (ordinary);  kill'_dce = N(S) - M_dce where M_dce = classes in the backward cone of the residual sorter
outputs (first derivation per class; greedy refinement optional).  Same conventions as semantic.py / verify_sl.py.
usage: python3 isolation.py fam.json [...]   (formats: keyfix SL json, or blockzero masked-sorter json {nx,ny,w,gates:[op-str..]})"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_sl import checks, restricted, canon, count

def load(path):
    c = json.load(open(path))
    if 'nx' not in c: return c
    n, w, ny = c['nx'], c['w'], c['ny']          # blockzero masked sorter -> keyfix format
    V = n * w
    def conv(x):
        if x == 0: return -1
        if x <= ny:
            i, j = divmod(x - 1, w - 1); return i * w + 1 + j
        if x <= ny + n: return (x - ny - 1) * w
        return V + (x - (ny + n + 1))
    gates = []
    for op, a, b in c['gates']:
        if op == 'xor': o4 = [0, 1, 1, 0]
        else:
            I, J = int(op[3]), int(op[4]); o4 = [((p ^ I) & (q ^ J)) for p in (0, 1) for q in (0, 1)]
        gates.append([o4, conv(a), conv(b)])
    return dict(n=n, w=w, gates=gates, outputs=[conv(x) for x in c['outputs']])

def analyse(c, R, k, side, greedy=False):
    n, w, V = c['n'], c['w'], R['V']
    top = lambda i: (0 if side == 0 else 1) if i == k else (1 if side == 0 else 0)
    fixed = {i * w: top(i) for i in range(n)}
    g, f, S2, F2 = restricted(c, fixed, R['var'], R['wires'], V)
    keep = [a for a in range(1 << V) if all(((a >> v) & 1) == b for v, b in fixed.items())]
    triv = {0} | {canon(x, S2, F2) for x in f}
    N1 = count(g, f, S2, F2)
    tg = [0] * ((n - 1) * (w - 1))
    for idx, a in enumerate(keep):
        ks = sorted(sum(((a >> (i * w + j)) & 1) << (w - 1 - j) for j in range(1, w)) for i in range(n) if i != k)
        for r, kv in enumerate(ks):
            for j in range(w - 1):
                if (kv >> (w - 2 - j)) & 1: tg[r * (w - 1) + j] |= 1 << idx
    targets = {canon(t, S2, F2) for t in tg} - triv
    wcls = [None] * V
    fi = 0
    for v in range(V):
        if v in fixed: wcls[v] = 0
        else: wcls[v] = canon(f[fi], S2, F2); fi += 1
    for t in range(len(c['gates'])): wcls.append(canon(g[t], S2, F2))
    cw = lambda x: 0 if x == -1 else wcls[x]
    der = {}
    for t, (op, a, b) in enumerate(c['gates']):
        cc = wcls[V + t]
        if cc in triv: continue
        der.setdefault(cc, []).append((cw(a), cw(b)))
    assert not (targets - set(der)), "targets not wires of image"
    need = set(); st = list(targets)
    while st:
        x = st.pop()
        if x in need or x in triv: continue
        need.add(x); st.extend(der[x][0])
    out = dict(N=R['N'], N1=N1, kill=R['N'] - N1, M_dce=len(need), kdce=R['N'] - len(need), ntg=len(targets))
    if greedy:
        def ok(K):
            avail = set(triv)
            for t, (op, a, b) in enumerate(c['gates']):
                cc = wcls[V + t]
                if cc in K and cc not in avail and cw(a) in avail and cw(b) in avail: avail.add(cc)
            return targets <= avail
        K = set(need)
        for x in sorted(K, key=lambda x: -len(der[x])):
            if x in targets: continue
            K.discard(x)
            if not ok(K): K.add(x)
        out['kgr'] = R['N'] - len(K)
    return out

def run(path, greedy=False):
    c = load(path); n, w = c['n'], c['w']
    R = checks(c)
    assert R['valid'] and (R['exact'] or R['comp']), path
    return n, w, R['N'], {(k, s): analyse(c, R, k, s, greedy) for k in range(n) for s in (0, 1)}

if __name__ == '__main__':
    for p in sys.argv[1:]:
        n, w, N, rows = run(p, greedy=True)
        print(f"{p}: n={n} w={w} N={N} 4w-2={4*w-2} 4w+4n-10={4*w+4*n-10}")
        for (k, s), r in rows.items():
            print(f"  k{k} side{s}: kill={r['kill']} kdce={r['kdce']} kgr={r['kgr']} N(S|iota)={r['N1']} M_dce={r['M_dce']}")
