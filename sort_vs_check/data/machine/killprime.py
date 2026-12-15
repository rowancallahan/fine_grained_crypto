"""Semantic kill' of a key fixing (definition: data/keyfix/SEMANTIC.md on lead/k8-column):
fix key k := 0^w or 1^w; image = restricted circuit; targets = the residual (n-1)-key sorter
outputs (output positions 1..n-1 for 0^w, 0..n-2 for 1^w); M = classes kept by the backward cone
from the targets after constant propagation and merging of equal/complementary functions;
kill' = N - M with N = classes of the (simplified) sorter.
Function merging: exact truth tables when n*w <= 16 ('exact'); otherwise signatures on R random
inputs ('signature', may merge functions that differ off the sample: then M is an underestimate
and kill' an overestimate by at most the number of false merges; R = 2048)."""
import random, json, sys
from circ import Circ, apply_tt, full_inputs, input_patterns, FULL_LIMIT, simplify, verify
import programs as P
import tricks as T

R = 2048

def classes_after(c, n, w, fixed, outs, seed=0):
    """number of distinct non-trivial classes in the backward cone of `outs` (wires of c),
    with inputs in `fixed` (dict p -> bit) set to constants"""
    N = c.N
    if N <= FULL_LIMIT:
        words, mask = full_inputs(N)
    else:
        rng = random.Random(seed)
        rows = [rng.getrandbits(N) for _ in range(R)]
        words, mask = input_patterns(N, rows), (1 << R) - 1
    words = list(words)
    for p, b in fixed.items():
        words[p] = mask if b else 0
    v = list(words)
    for a, b2, tt in c.gates:
        v.append(apply_tt(tt, v[a], v[b2], mask))
    # backward cone over gates, keeping only first gate of each class
    live = set(outs); stack = list(outs)
    while stack:
        x = stack.pop()
        if x >= N:
            a, b2, _ = c.gates[x - N]
            for y in (a, b2):
                if y not in live: live.add(y); stack.append(y)
    inputs_cls = set()
    for p in range(N):
        if p not in fixed:
            f = v[p]; inputs_cls.add(min(f, f ^ mask))
    cls = set()
    for x in live:
        if x < N: continue
        f = v[x]; key = min(f, f ^ mask)
        if key == 0 or key in inputs_cls: continue   # constants and literals are trivial
        cls.add(key)
    return len(cls)

def kill_table(c, n, w):
    N_cls = classes_after(c, n, w, {}, c.outputs)
    res = []
    for k in range(n):
        for side in (0, 1):
            fixed = {k * w + j: side for j in range(w)}
            pos = range(1, n) if side == 0 else range(0, n - 1)
            outs = [c.outputs[p * w + j] for p in pos for j in range(w)]
            M = classes_after(c, n, w, fixed, outs)
            res.append((k, side, N_cls - M))
    return N_cls, res

def designs(n, w):
    d = {}
    for name in ('batcher', 'insertion', 'oddeven_transposition'):
        d[name] = P.sorter_net(n, w, P.NETWORKS[name](n))
    d['rank_route'] = T.build_rank(n, w)[0]
    if w <= 4 and (1 << w) * n <= 4096:
        d['bucket'] = T.build_bucket(n, w)[0]
    return d

if __name__ == '__main__':
    out = []
    for w in [int(x) for x in sys.argv[1].split(',')]:
        for n in range(3, 9):
            for name, c in designs(n, w).items():
                if n * w <= 16: c = simplify(c)
                verify(c, 'sort', n, w)
                N_cls, res = kill_table(c, n, w)
                mx = max(r[2] for r in res); mn = min(r[2] for r in res)
                rec = dict(n=n, w=w, design=name, size=c.size, N_classes=N_cls,
                           max_kill=mx, min_kill=mn, max_per_w=round(mx / w, 2), min_per_w=round(mn / w, 2),
                           mode='exact' if n * w <= 16 else 'signature')
                out.append(rec); print(json.dumps(rec), flush=True)
    json.dump(out, open(f'killprime_{sys.argv[1].replace(",","_")}.json', 'w'), indent=0)
