import json, sys, itertools
def tables(n, gates):
    R = 1 << n; M = (1 << R) - 1
    t = [sum(1 << a for a in range(R) if a >> i & 1) for i in range(n)]
    for a, b, tt in gates:
        x, y = t[a], t[b]; r = 0
        for p, q in itertools.product((0, 1), repeat=2):
            if tt[2*p+q]: r |= (x if p else M ^ x) & (y if q else M ^ y)
        t.append(r)
    return t
def nrm(f, R): return f ^ ((1 << R) - 1) if f & 1 else f
def classes(n, fs):
    R = 1 << n; V = [nrm(sum(1 << a for a in range(R) if a >> i & 1), R) for i in range(n)]
    return {nrm(f, R) for f in fs} - {0} - set(V)
def restrict(n, f, v, c):
    R = 1 << n; return sum(1 << a for a in range(R) if f >> ((a | 1 << v) if c else (a & ~(1 << v))) & 1)
def kills(n, gates):
    t = tables(n, gates)[n:]; N = len(classes(n, t))
    return N, {(v, c): N - len(classes(n, [restrict(n, f, v, c) for f in t])) for v in range(n) for c in (0, 1)}
if __name__ == '__main__':
    for line in open(sys.argv[1]):
        d = json.loads(line)['circuit']
        if d['kind'] == 'sort' and d['w'] == 1:
            N, k = kills(d['n'], d['gates']); print(d['n'], d['size'], 'N=', N, 'kills', sorted(k.values()), 'max', max(k.values()))
