# complement gates that are 1 at row 0 (and fix readers), so every table is zero-preserving
import json, sys
d = json.load(open(sys.argv[1])); gs = [list(g) for g in d['circuits'][int(sys.argv[2])]]; n = d['n']
def bit(tt, a, b): return (tt >> (2 * a + b)) & 1
def mk(f): return sum(f(a, b) << (2 * a + b) for a in (0, 1) for b in (0, 1))
val0 = [0] * n
for k, (a, b, tt) in enumerate(gs):
    va, vb = val0[a], val0[b]
    # readers see original values; if a parent was complemented, its stored value is 0 but true value 1
    v = bit(tt, va, vb)
    val0.append(v)
flip = [False] * n + [val0[n + k] == 1 for k in range(len(gs))]
out = []
for k, (a, b, tt) in enumerate(gs):
    fa, fb, fo = flip[a], flip[b], flip[n + k]
    out.append([a, b, mk(lambda x, y: bit(tt, x ^ fa, y ^ fb) ^ fo)])
print(json.dumps({'n': n, 'w': d['w'], 'circuits': [out]}))
