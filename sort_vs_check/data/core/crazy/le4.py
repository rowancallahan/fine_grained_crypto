import random
from lib import *
rnd = random.Random(7)
gt = 0
for row in range(8):
    a, b, t = row & 1, (row >> 1) & 1, (row >> 2) & 1
    if (a and not b) or (a == b and t): gt |= 1 << row
gad, _ = synth(3, 4, [gt], count=1000, tlimit=60)
n3, o3, r3, _ = load('LE3_9w')
n, outs = spec_le(4); target = outs[0] ^ ((1 << 256) - 1)
out = []
for g3, f3, _ in rnd.sample(r3, 500):
    tt3 = evalc(6, g3); tn = [i for i in range(6, 15) if tt3[i] == (o3[0] ^ ((1 << 64) - 1))][0]
    base = [(a + 2, b + 2, op) for a, b, op in g3]; tnode = tn + 2
    gg, fg, og = rnd.choice(gad)
    mp = lambda x: x if x < 2 else (tnode if x == 2 else x - 3 + 8 + 9)
    gl = list(base)
    for a, b, op in gg:
        A, B = mp(a), mp(b)
        if A > B: A, B, op = B, A, (op[1], op[0], op[2])
        gl.append((A, B, op))
    tts = evalc(8, gl); assert target in tts[8:]
    out.append((gl, frozenset(tts[8:]), None))
save('LE4_13c', (n, outs, out, 'composed'))
print('LE4 composed', len(out), 'gadgets', len(gad))
