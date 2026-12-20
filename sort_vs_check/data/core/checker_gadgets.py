"""Exact B2 costs of the three-key checker's level gadgets (synth.py).
top: inputs a,b,c (top bits), cab=[low a <= low b], cbc=[low b <= low c]; output [a<=b]&[b<=c] for the full keys.
mid: two carries in, two out, minimised over re-encodings of the 2-bit state (bijections, mod bit negation/swap)."""
import sys, os, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'experiments'))
from synth import synth
maj = lambda x, y, z: int(x + y + z >= 2)
def le(x, y, carry): return int(x < y or (x == y and carry))
top = [((a, b, c, p, q), (le(a, b, p) & le(b, c, q),)) for a, b, c, p, q in itertools.product((0, 1), repeat=5)]
mode = sys.argv[1]
if mode == 'top':
    lo = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    tl = int(sys.argv[3]) if len(sys.argv) > 3 else 1800
    for s in range(lo, 10):
        r = synth(5, top, s, tlim=tl); print('top size', s, 'SAT' if r not in (None, 'unk') else r, flush=True)
        if r not in (None, 'unk'): print(r); break
else:
    S = list(itertools.product((0, 1), repeat=2))
    def canon(f):  # bijection {0,1}^2 -> {0,1}^2 as tuple; mod output negations and swap
        best = None
        for sw in (0, 1):
            for n0, n1 in itertools.product((0, 1), repeat=2):
                g = tuple((f[s][sw] ^ n0, f[s][1 - sw] ^ n1) for s in range(4))
                best = g if best is None or g < best else best
        return best
    encs = {}
    for perm in itertools.permutations(S):
        encs.setdefault(canon(perm), perm)
    reps = list(encs.values()); print('encoding classes', len(reps), flush=True)
    only = int(sys.argv[2]) if len(sys.argv) > 2 else None
    for ei, Ein in enumerate(reps):
        if only is not None and ei != only: continue
        for eo, Eout in enumerate(reps):
            rows = []
            for a, b, c in itertools.product((0, 1), repeat=3):
                for st in range(4):
                    cab, cbc = S[st]
                    nab, nbc = maj(1 - a, b, cab), maj(1 - b, c, cbc)
                    rows.append(((a, b, c) + Ein[st], Eout[S.index((nab, nbc))]))
            res = None
            for s in range(5, 8):
                r = synth(5, rows, s, tlim=900)
                if r not in (None, 'unk'): res = s; break
                if r == 'unk': res = f'unk@{s}'; break
            print('in', ei, 'out', eo, 'min size', res if res else '>=8', flush=True)
