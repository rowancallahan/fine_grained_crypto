"""R1 family: promise satisfiable for every (s, low data); half-Benes circuits are valid exactly on it."""
import sys, os, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from place_rec import promise_sample, check_promise, verify
def r1_family(n, w, rng):
    s = [rng.randrange(2) for _ in range(n // 2)]; xs = []
    for i in range(n // 2):
        for top in (s[i], 1 - s[i]): xs.append(top << (w - 1) | rng.randrange(1 << (w - 1)) if rng.random() < .7 else top << (w - 1))
    # promise_sample ranks by key value => top bit decides class => rank top bit = key top bit
    return promise_sample(n, w, rng, keys=xs)
if __name__ == '__main__':
    rng = random.Random(3); ok = True
    for n in (4, 8):
        for w in (2, 3, 4):
            b = (n - 1).bit_length()
            for _ in range(500):
                xs, bits = r1_family(n, w, rng); ok &= check_promise(xs, bits, n, w, b)
                rk = [int(''.join(map(str, bits[n * w + i * b:n * w + i * b + b])), 2) for i in range(n)]
                ok &= all((rk[i] >> (b - 1)) == (xs[i] >> (w - 1)) for i in range(n))   # advice top bit = key top bit (identification holds)
                ok &= all(((xs[2 * i] >> (w - 1)) ^ (xs[2 * i + 1] >> (w - 1))) == 1 for i in range(n // 2))
    print('R1 promise satisfiable and identifications hold on all samples:', ok)
    # exhaustive n=4, w=3: every (s, low data) has a promise point
    cnt = 0
    for s in itertools.product((0, 1), repeat=2):
        for lows in itertools.product(range(4), repeat=4):
            tops = [s[0], 1 - s[0], s[1], 1 - s[1]]; xs = [t << 2 | l for t, l in zip(tops, lows)]
            _, bits = promise_sample(4, 3, rng, keys=xs); assert check_promise(xs, bits, 4, 3, 2); cnt += 1
    print('exhaustive n=4 w=3: all', cnt, '(s,low) points have a promise advice')
    for nm in ('half_mux', 'half_rank'):
        for n in (4, 8):
            for w in (2, 3, 4):
                print(nm, n, w, 'valid on R1 family:', verify(nm, n, w, family=r1_family), '| valid on general PLACE promise:', verify(nm, n, w))
