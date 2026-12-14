"""Exact search (n=2,w=2): smallest B such that an SL family containing the sorter has loss<=B under all 4 extreme key fixings.
Loss is monotone under adding classes, so DFS with pruning; iterative deepening on N."""
import sys, itertools
n, w = 2, 2; V = 4; S = 1 << V; FULL = (1 << S) - 1
var = [sum(1 << a for a in range(S) if (a >> v) & 1) for v in range(V)]
def norm(t): return t ^ FULL if t & 1 else t
def sort_out():
    out = []
    want = [0] * 4
    for a in range(S):
        ks = sorted(sum(((a >> (i * w + j)) & 1) << (w - 1 - j) for j in range(w)) for i in range(n))
        for i, k in enumerate(ks):
            for j in range(w):
                if (k >> (w - 1 - j)) & 1: want[i * w + j] |= 1 << a
    return [norm(x) for x in want]
OUT = sort_out()
restr = []
for k in range(n):
    for c in (0, 3):
        idx = [a for a in range(S) if all(((a >> (k * w + j)) & 1) == ((c >> (w - 1 - j)) & 1) for j in range(w))]
        free = [v for v in range(V) if v // w != k]
        restr.append(idx)
def rkey(t, idx):
    r = 0
    for q, a in enumerate(idx):
        if (t >> a) & 1: r |= 1 << q
    m = (1 << len(idx)) - 1
    return r ^ m if r & 1 else r
RT = [{0} | {rkey(var[v], idx) for v in range(V)  if True} for idx in restr]
# trivial set: 0 and free vars only (fixed vars become constants -> key 0)
RT = []
for k, idx in enumerate(restr):
    free = [v for v in range(V) if v // w != k // 2]
    RT.append({0} | {rkey(var[v], idx) for v in free})
TRIV = {0} | {norm(v) for v in var}
B = int(sys.argv[1]); MAXN = int(sys.argv[2]); MAXNONOUT = int(sys.argv[3]) if len(sys.argv)>3 else 99
seen = set(); best = [None]
def dfs(members, wires, rcls, loss, depth):
    # members: frozenset normed classes; wires: list of normed (classes of wires incl. vars)
    key = members
    if key in seen: return False
    seen.add(key)
    need = [o for o in OUT if o not in members]
    if not need: best[0] = list(wires); return True
    if len(need) > MAXN - depth: return False
    for r in range(len(restr)):
        if loss[r] + sum(1 for o in need if rkey(o, restr[r]) in RT[r]) > B: return False
    if sum(1 for m in members if m not in OUT) > MAXNONOUT: return False
    cand = {}
    L = len(wires)
    for x in range(L):
        for y in range(x + 1, L):
            a, b = wires[x], wires[y]
            for t in (a ^ b, a & b, a & (b ^ FULL), (a ^ FULL) & b, (a ^ FULL) & (b ^ FULL)):
                nt = norm(t)
                if nt in TRIV or nt in members or nt in cand: continue
                cand[nt] = 1
    # outputs first
    for nt in sorted(cand, key=lambda t: t not in OUT):
        keys = [rkey(nt, idx) for idx in restr]
        nl = list(loss); ok = True
        newr = []
        for r, kk in enumerate(keys):
            if kk in RT[r] or kk in rcls[r]: nl[r] += 1
            if nl[r] > B: ok = False; break
        if not ok: continue
        nr = [set(s) for s in rcls]
        for r, kk in enumerate(keys):
            if not (kk in RT[r] or kk in rcls[r]): nr[r].add(kk)
        if dfs(members | {nt}, wires + [nt], nr, nl, depth + 1): return True
    return False
base_wires = [norm(v) for v in var]
# wires include vars; but a "wire" and its complement both usable (handled by polarity ops)
ok = dfs(frozenset(), base_wires, [set() for _ in restr], [0] * 4, 0)
print('B', B, 'MAXN', MAXN, 'found', ok, 'states', len(seen))
if ok: print(best[0][len(var):])
