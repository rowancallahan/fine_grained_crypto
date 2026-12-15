"""(b) position counting: families of restrictions rho_p, F_p = circuit functions non-trivial under rho_p
but trivial (constant or literal) under every later rho_q (q>p, any role) [also strict: every q != p].
usage: positions.py CIRCUIT.json FAMILY   FAMILY in C | I3 | D1 | D2
 C : bits < p of all 3 keys := 0                      (nested constants)
 I3: bits < p of keys b,c := bits of a               (nested identification)
 D1: x=y=z above p (identified), x_p=0,y_p=1,z_p free (roles: 6 ordered (x,y), loner z)
 D2: x=y above p, x_p=0,y_p=1, z entirely free
 rho_inf (all identified / all const) is always included as the last member.
Gate = member of the output cone; trivial = constant or +-literal of a free variable."""
import sys, json, itertools

def load(path):
    d = json.load(open(path)); n, W = d['n'], d['w']; N = n*W
    gates = []
    for g in d['gates']:
        if isinstance(g[0], list): gates.append((g[1], g[2], g[0]))
        else: gates.append((g[0], g[1], g[2]))
    outs = d.get('outputs') or list(range(len(gates)+N-n*W, len(gates)+N))
    return n, W, gates, outs

def cone(N, gates, outs):
    need, st = set(), list(outs)
    while st:
        x = st.pop()
        if x < N or x in need: continue
        need.add(x); a, b, _ = gates[x-N]; st += [a, b]
    return sorted(need)

def evaluate(n, W, gates, rest):
    """rest: dict input index -> ('c',0/1) or ('v',k,neg). returns tables (ints) for all wires, V."""
    N = n*W
    vs = sorted({r[1] for r in rest.values() if r[0] == 'v'}); V = len(vs); idx = {v: i for i, v in enumerate(vs)}
    R = 1 << V; full = (1 << R) - 1
    # table of variable i: bit r set iff bit i of r set
    def vt(i):
        t = 0
        for r in range(R):
            if (r >> i) & 1: t |= 1 << r
        return t
    vtabs = [vt(i) for i in range(V)]
    T = []
    for p in range(N):
        r = rest[p]
        if r[0] == 'c': T.append(full if r[1] else 0)
        else: T.append(vtabs[idx[r[1]]] ^ (full if r[2] else 0))
    for a, b, f in gates:
        x, y = T[a], T[b]; nx, ny = full ^ x, full ^ y
        t = 0
        if f[0]: t |= nx & ny
        if f[1]: t |= nx & y
        if f[2]: t |= x & ny
        if f[3]: t |= x & y
        T.append(t)
    return T, vtabs, full

def restrictions(n, W, fam):
    """list of (label, rest-dict) ordered by p; last = inf."""
    P = lambda k, j: k*W + j
    out = []
    if fam == 'C':
        for p in range(W+1):
            r = {}
            for k in range(3):
                for j in range(W):
                    r[P(k, j)] = ('c', 0) if j < p else ('v', P(k, j), 0)
            out.append(((p,), r))
    elif fam == 'I3':
        for p in range(W+1):
            r = {}
            for k in range(3):
                for j in range(W):
                    r[P(k, j)] = ('v', P(0, j), 0) if (j < p and k > 0) else ('v', P(k, j), 0)
            out.append(((p,), r))
    else:
        for p in list(range(W)) + ['inf']:
            for (x, y) in itertools.permutations(range(3), 2):
                z = 3-x-y; r = {}
                for j in range(W):
                    pp = W if p == 'inf' else p
                    if j < pp:
                        r[P(x, j)] = ('v', P(x, j), 0); r[P(y, j)] = ('v', P(x, j), 0)
                        r[P(z, j)] = ('v', P(x, j), 0) if fam == 'D1' else ('v', P(z, j), 0)
                    elif j == pp:
                        r[P(x, j)] = ('c', 0); r[P(y, j)] = ('c', 1); r[P(z, j)] = ('v', P(z, j), 0)
                    else:
                        for k in range(3): r[P(k, j)] = ('v', P(k, j), 0)
                if p == 'inf' and fam == 'D2':
                    for j in range(W): r[P(z, j)] = ('v', P(z, j), 0)
                out.append(((W if p == 'inf' else p, (x, y)), r))
    return out

def trivial(t, vtabs, full):
    if t == 0 or t == full: return True
    return any(t == v or t == v ^ full for v in vtabs)

def norm(t, full): return t if not (t & 1) else t ^ full

def run(path, fam, verbose=True):
    n, W, gates, outs = load(path); N = n*W
    cn = cone(N, gates, outs)
    rs = restrictions(n, W, fam)
    info = {}
    for lab, r in rs:
        T, vtabs, full = evaluate(n, W, gates, r)
        triv = {g: trivial(T[g], vtabs, full) for g in cn}
        cls = {g: norm(T[g], full) for g in cn}
        info[lab] = (triv, cls)
    labs = [l for l, _ in rs]
    def pos(l): return l[0]
    res = []
    for p in range(W if fam in ('D1', 'D2') else W):
        mine = [l for l in labs if pos(l) == p]
        later = [l for l in labs if pos(l) > p]; other = [l for l in labs if pos(l) != p]
        best = None
        for l in mine:
            triv, cls = info[l]
            A = [g for g in cn if not triv[g]]
            F1 = [g for g in A if all(info[q][0][g] for q in later)]
            F2 = [g for g in A if all(info[q][0][g] for q in other)]
            c = lambda F: len({cls[g] for g in F})
            row = (l, len(A), len(F1), c(F1), len(F2), c(F2))
            if best is None or (row[3], row[1]) > (best[3], best[1]): best = row
        res.append((p, best))
    tot1 = sum(b[3] for _, b in res); tot2 = sum(b[5] for _, b in res)
    if verbose:
        print(f"{path.split('/')[-1]} n={n} w={W} cone={len(cn)} fam={fam}")
        for p, b in res:
            print(f"  p={p} role={b[0][1] if len(b[0])>1 else ''} alive={b[1]} F_later gates={b[2]} classes={b[3]} | F_strict gates={b[4]} classes={b[5]}")
        print(f"  sum classes F_later={tot1}  F_strict={tot2}   (need 8w-4={8*W-4}, proved 7w-1={7*W-1})")
    return tot1, tot2

if __name__ == '__main__':
    run(sys.argv[1], sys.argv[2])
