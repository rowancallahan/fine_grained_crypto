"""Test size(C_{n,w}) >= 2*size(C_{n/2,w-1}) + 4*(n/2)*(w+b-2) on the explicit constructions (gate counts), and growth
ratios size/(n w log2 n).  Only upper bounds on PLACE: this cannot confirm or refute the inequality for PLACE itself."""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from place_rec import build, oem_pairs
def size(name, n, w): return len(build(name, n, w)[0].g)
if __name__ == '__main__':
    print('construction n w size | 2*size(n/2,w-1)+4(n/2)(w+b-2) | slack')
    for name in ('mux', 'ranknet', 'sorter'):
        for n in (4, 8, 16):
            for w in (3, 4, 6):
                b = (n - 1).bit_length(); s = size(name, n, w); rhs = 2 * size(name, n // 2, w - 1) + 4 * (n // 2) * (w + b - 2)
                print(f'{name} {n} {w} {s} | {rhs} | {s - rhs}')
    print('\nsize/(n*w*log2 n) (Batcher-based; w = 2*log2 n and w=64):')
    for name in ('ranknet', 'sorter'):
        for n in (4, 8, 16, 32, 64, 128):
            lg = n.bit_length() - 1; row = []
            for w in (2 * lg, 64):
                row.append(round(size(name, n, w) / (n * w * lg), 2))
            print(name, n, 'comparators', len(oem_pairs(n)), 'ratio', row)
    print('\nBenes switch count n log n - n/2 switches x 4 gates/bit => 4*(log2 n - 1/2) per key bit; mux: n^2 per bit.')
