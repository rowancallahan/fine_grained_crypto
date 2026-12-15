"""(c) the 8th class at width 0->: the optimal 8-gate Four8 solution (data/chain27/v1_8_solution.txt),
its classes under t:=0 and t:=1.  Shows which gate is the class that no kill-count sees."""
import itertools, re
src = open(__file__.rsplit('/data/core', 1)[0] + '/data/chain27/v1_8_solution.txt').read()
G = {}
for m in re.finditer(r'g (\d+) \((\d+), (\d+)\) \[([\d, ]+)\]', src):
    G[int(m.group(1))] = (int(m.group(2)), int(m.group(3)), [int(x) for x in m.group(4).split(',')])
outs = [11, 10, 6]
names = {0: 't', 1: 'a', 2: 'b', 3: 'c'}
def val(r, tfix=None):
    v = list(r)
    if tfix is not None: v[0] = tfix
    for g in sorted(G):
        a, b, f = G[g]; v.append(f[2*v[a]+v[b]])
    return v
rows = list(itertools.product((0, 1), repeat=4))
def table(g, tfix=None): return tuple(val(r, tfix)[g] for r in rows if tfix is None or r[0] == tfix)
def kind(tb):
    n = len(tb)
    if len(set(tb)) == 1: return 'const'
    for i, nm in names.items():
        for sg in (0, 1):
            lit = tuple((r[i] ^ sg) for r in rows if True)
    return 'nontriv'
def lit_or_const(tb, tfix):
    rs = [r for r in rows if tfix is None or r[0] == tfix]
    if len(set(tb)) == 1: return 'const'
    for i in range(4):
        for sg in (0, 1):
            if tb == tuple(r[i] ^ sg for r in rs): return ('~' if sg else '') + names[i]
    return None
print("gate: in1 in2 tt | under t=0 | under t=1")
for g in sorted(G):
    a, b, f = G[g]
    print(f"g{g}: ({a},{b}) {f} | t=0: {lit_or_const(table(g,0),0) or 'class'} | t=1: {lit_or_const(table(g,1),1) or 'class'}", "(output)" if g in outs else "")
def cls(tfix):
    S = set()
    for g in sorted(G):
        tb = table(g, tfix)
        if lit_or_const(tb, tfix): continue
        S.add(min(tb, tuple(1-x for x in tb)))
    return S
print("classes: t free 8, t=0:", len(cls(0)), " t=1:", len(cls(1)))
