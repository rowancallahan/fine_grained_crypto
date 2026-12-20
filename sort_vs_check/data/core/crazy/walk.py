import sys, time, random
from lib import *
name, r, seed, tl, kfree = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
rnd = random.Random(seed)
n, outs = spec_le(3)
target = outs[0] ^ ((1 << 64) - 1)
found = {}  # fam -> gates
def add(gates):
    tts = evalc(n, gates); assert target in tts[n:], 'not LE3'
    fam = frozenset(tts[n:])
    if len(fam) != len(gates): return False
    if fam in found: return False
    found[fam] = gates; return True
if r == 9:
    _, _, le2, _ = load('LE2_5')
    # gadget g(a,b,t) = a&~b | (a==b)&t on 3 inputs (a=0,b=1,t=2)
    gt = 0
    for row in range(8):
        a, b, t = row & 1, (row >> 1) & 1, (row >> 2) & 1
        if (a and not b) or (a == b and t): gt |= 1 << row
    gad, _ = synth(3, 4, [gt], count=1000, tlimit=60)
    print('gadgets', len(gad), flush=True)
    for g2, f2, oi in le2:
        base = [((a + 2), (b + 2), op) for a, b, op in g2]  # inputs 0..3 -> 2..5 ; gates 4+i -> 6+i
        tnode = oi[0] + 2
        for gg, fg, og in gad:
            mp = lambda x: x if x < 2 else (tnode if x == 2 else x - 3 + 6 + 5)
            gates = base + [tuple(sorted((mp(a), mp(b)))) + (None,) for a, b, op in gg]
            # fix op orientation after sort
            gl = list(base)
            for a, b, op in gg:
                A, B = mp(a), mp(b)
                if A > B: A, B, op = B, A, (op[1], op[0], op[2])
                gl.append((A, B, op))
            add(gl)
else:
    for nm in sys.argv[6].split(','):
        _, _, rs, _ = load(nm)
        for g, f, oi in rs: add(g)
print('seeds', len(found), flush=True)
t0 = time.time(); it = 0; last = 0
queue = list(found.keys())
while time.time() - t0 < tl:
    fam = rnd.choice(queue) if rnd.random() < 0.5 else queue[-1 - rnd.randrange(min(len(queue), 50))]
    gates = found[fam]; tts = evalc(n, gates)
    free = set(rnd.sample(range(r), kfree))
    fixed = {n + i: tts[n + i] for i in range(r) if i not in free}
    res, st = synth(n, r, outs, count=200, tlimit=20, distinct=False, used=True, fixed=fixed)
    new = 0
    for g, f, oi in res:
        if add(g): queue.append(f); new += 1
    it += 1
    if it % 20 == 0 or time.time() - last > 30:
        last = time.time()
        print(it, 'found', len(found), 'time', round(time.time() - t0), flush=True)
        save(name, (n, outs, [(g, f, None) for f, g in found.items()], 'walk'))
save(name, (n, outs, [(g, f, None) for f, g in found.items()], 'walk'))
print('done', len(found))
