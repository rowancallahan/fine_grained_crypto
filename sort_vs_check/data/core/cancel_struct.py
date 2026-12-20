"""Structure of cancellation gates (see cancel_count.py) in stored sorter circuits.
For level j (low part = lowest j bits of every key, high part = the rest):
  cancellation gate g: independent of the low part, with a gate input depending on it.
  For each low-dependent parent u of g:
   (i)  tie-breaker test: u depends on the low part only on high-part ties, i.e. for every high-part value h
        where u|h is non-constant in the low bits, at least two keys have equal high parts.
   (ii) chain test: u depends on some bit of EVERY low level (bit positions w-j .. w-1).
Prints per level: #cancellation gates, #distinct low-dependent parents, #parents passing (i), #passing (ii).
usage: python3 cancel_struct.py files...
"""
import sys, json, itertools
def load(p):
    try: c = json.load(open(p))
    except Exception: return None
    if not isinstance(c, dict) or 'gates' not in c or c.get('n') is None or c.get('w') is None: return None
    gs = []
    for g in c['gates']:
        if not (isinstance(g, list) and len(g) == 3): return None
        if isinstance(g[0], list): op, a, b = g
        elif isinstance(g[2], list): a, b, op = g
        else: return None
        gs.append((tuple(op), a, b))
    return c['n'], c['w'], gs
def run(p):
    r = load(p)
    if r is None: return None
    n, w, gs = r
    V = n * w; P = 1 << V
    X = [sum(((x >> v) & 1) << x for x in range(P)) for v in range(V)]
    vals = list(X)
    def val(i): return 0 if i == -1 else vals[i]
    for op, a, b in gs:
        u, v = val(a), val(b); f = 0
        for x in range(P): f |= op[2 * ((u >> x) & 1) + ((v >> x) & 1)] << x
        vals.append(f)
    def depbit(f, l): return any(((f >> x) & 1) != ((f >> (x ^ (1 << l))) & 1) for x in range(P))
    res = []
    for j in range(1, w):
        low = [k * w + b for k in range(n) for b in range(w - j, w)]
        lowmask = sum(1 << l for l in low)
        D = [any(depbit(vals[V + k], l) for l in low) for k in range(len(gs))]
        canc = [k for k, (op, a, b) in enumerate(gs) if not D[k] and ((a >= V and D[a - V]) or (b >= V and D[b - V]))]
        parents = sorted({i for k in canc for i in gs[k][1:] if i >= V and D[i - V]})
        def highpart(x, key): return tuple((x >> (key * w + b)) & 1 for b in range(w - j))
        ok_i = ok_ii = 0
        for i in parents:
            f = vals[i]; good = True
            hs = {}
            for x in range(P):
                h = x & ~lowmask
                hs.setdefault(h, set()).add((f >> x) & 1)
            for h, s in hs.items():
                if len(s) > 1:
                    hp = [highpart(h, k) for k in range(n)]
                    if len(set(hp)) == n: good = False; break
            ok_i += good
            levels = [any(depbit(f, k * w + b) for k in range(n)) for b in range(w - j, w)]
            ok_ii += all(levels)
        res.append((j, len(canc), len(parents), ok_i, ok_ii))
    return n, w, len(gs), res
if __name__ == '__main__':
    for p in sys.argv[1:]:
        r = run(p)
        if r is None: continue
        n, w, s, res = r
        print(f"{p}\tn={n} w={w} gates={s}\t" + "; ".join(f"L{j}: canc={c} parents={q} tiebreak={a} chain={b}" for j, c, q, a, b in res))
