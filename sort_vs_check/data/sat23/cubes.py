"""Cube enumeration: a cube fixes (input pair, op code) of the first k gates (gate N..N+k-1).
Op code = f01 + 2*f10 + 4*f11 in {1,2,3,4,7} (normal, non-degenerate). Prefixes are exactly the
assignments allowed by the base constraints that involve only the first k gates (colex order of consecutive
gate pairs, increasing code on equal pairs, E2 of enc.py), so every model of the base CNF extends exactly one cube."""
import itertools
CODES = (1, 2, 3, 4, 7)
def pairs(i): return [(j, k) for k in range(i) for j in range(k)]   # j<k<i
def colex(p): return (p[1], p[0])
def gen_prefixes(N, k, extra=2, start=()):
    def rec(pre):
        if len(pre) == k: yield list(pre); return
        i = N + len(pre)
        for p in pairs(i):
            for c in CODES:
                if pre:
                    pp, pc = pre[-1]
                    if colex(p) < colex(pp): continue          # enc.py: consecutive gates in colex order
                    if p == pp and c <= pc: continue            # same pair: strictly increasing code
                if extra >= 2:
                    # E2: earlier gate g reads q=(j,k); gate i may not read (j,g) or (k,g)
                    if any(p[1] == N + t and p[0] in q for t, (q, _) in enumerate(pre)): continue
                pre.append((p, c)); yield from rec(pre); pre.pop()
    yield from rec(list(start))
def cid(prefix): return '|'.join('%d.%d:%d' % (p[0], p[1], c) for p, c in prefix)
def lits(B, prefix):
    N = B['N']; out = []
    for t, ((j, k), c) in enumerate(prefix):
        i = N + t
        out.append(B['S'][i, j, k])
        for bit, pq in enumerate(((0, 1), (1, 0), (1, 1))):
            out.append(B['F'][i, *pq] if (c >> bit) & 1 else -B['F'][i, *pq])
    return out
if __name__ == '__main__':
    import sys
    N = int(sys.argv[1])
    for k in range(1, 5): print(k, sum(1 for _ in gen_prefixes(N, k)))
