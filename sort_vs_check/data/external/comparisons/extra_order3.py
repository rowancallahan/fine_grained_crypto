"""Upper bound E(w) <= 8w on distinct keys: ORDER3 from (a,b,c) and sorted (s0,s1,s2) with 4 equality tests (each 2w-1 gates) + 4 gates.
Counts gates explicitly and verifies on all distinct triples (and shows where ties break it)."""
import itertools
def eq_gates(w): return w + (w - 1)       # w XNORs + (w-1) ANDs
def run(w, ties=False):
    bad = 0; tot = 0
    for a, b, c in itertools.product(range(1 << w), repeat=3):
        if not ties and len({a, b, c}) < 3: continue
        s = sorted((a, b, c)); tot += 1
        Ea0, Eb0, Ea2, Eb2 = a == s[0], b == s[0], a == s[2], b == s[2]
        u = Ea2 or Eb2
        out = (Ea0 or Eb2, Ea0 or (not u), Eb0 or (not u))
        tgt = (a < b, a < c, b < c)
        if out != tgt: bad += 1
    return bad, tot
for w in (1, 2, 3, 4):
    print('w', w, 'gates', 4 * eq_gates(w) + 4, '= 8w-0 ->', 8 * w, 'distinct-keys errors/total', run(w), ' with ties errors/total', run(w, True) if w <= 3 else '')
