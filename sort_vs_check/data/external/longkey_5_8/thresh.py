#!/usr/bin/env python3
import math
"""Item 4: n-1 thresholds [x>=a_r] on one w-bit variable.
 suffix-chain construction cost (N metric: nontrivial classes) = distinct intermediate functions [x mod 2^l >= a mod 2^l],
 maximised over A (adversary), and exact SAT NF for tiny (n,w) (all A).   usage: thresh.py sat | big"""
import sys, itertools, random
sys.path.insert(0, '.')
from lk import *

def suffix_cost(A, w):
    tts = []
    for a in A:
        for l in range(2, w + 1):
            s = a % (1 << l)
            tts.append(tt_of(lambda x, s=s, l=l: (x % (1 << l)) >= s, w))
    N, Mx = classes(tts, w)
    return len(N)

def suffix_formula(A, w):  # cheap: distinct nonzero (l, a mod 2^l), excluding the top-bit literal s = 2^(l-1)
    return len({(l, a % (1 << l)) for a in A for l in range(2, w + 1) if a % (1 << l) not in (0, 1 << (l - 1))})

def trie_msb_cost(A, w):
    """MSB-first: x>=a  =  gt_p or (eq_p and ge_rest).  A simple upper bound: number of distinct (prefix) trie nodes *2 (eq and gt/ge pair); reported only as a comparison."""
    nodes = {(l, a >> (w - l)) for a in A for l in range(1, w)}
    return 2 * len(nodes)

if __name__ == '__main__':
    if sys.argv[1] == 'sat':
        for w in (3, 4):
            for k in (2, 3, 4):   # k = n-1 thresholds
                if k > (1 << w) - 1: continue
                best = {}
                for A in itertools.combinations(range(1, 1 << w), k):
                    tts = thresholds(A, w)
                    row = []
                    for mode in ('b2', 'nand'):
                        T = prep_targets(tts, w, mode)
                        row.append(minsize(T, w, mode, hi=40, cap=120))
                    best[A] = (len(prep_targets(tts, w, 'b2')), row[0], row[1], suffix_cost(A, w))
                mx = max(v[1][0] for v in best.values()); mxm = max(v[2][0] for v in best.values())
                a = [A for A, v in best.items() if v[1][0] == mx][0]
                print(f"w={w} n-1={k}: max_A NF_N = {mx} (A={a}, suffix-chain {best[a][3]}, nontrivial outs {best[a][0]}); max_A NF_M = {mxm}; "
                      f"min_A NF_N = {min(v[1][0] for v in best.values())}; unresolved: {sum(1 for v in best.values() if v[1][1] is None)}", flush=True)
    else:
        random.seed(2)
        for w in (8,):
            for k in (4, 7, 15, 31, 63):
                best = (-1, None)
                for rep in range(300):
                    A = sorted(random.sample(range(1, 1 << w), k)); c = suffix_formula(A, w)
                    if c > best[0]: best = (c, A)
                A = best[1]
                print(f"w={w} n-1={k}: adversarial suffix-chain cost {best[0]} (formula);  (n-1)(w-log2 n)+~2n = {(k)*(w-math.log2(k+1))+2*k:.0f} ; (n-1)(w-2) = {k*(w-2)}; msb trie 2*nodes {trie_msb_cost(A,w)}")
