# Exact 3-key sorters at (3,1), (3,2) and which pair comparisons they contain

Summary (plain):
1. SORT(3,1) = 6 exactly (SAT: 3..5 UNSAT, 6 SAT; 12 optimal circuits, 6 distinct gate-function sets, enumeration exhausted). 3*CMP(1) = 3, so 6 >= 3 and the bound holds with K = 0 (slack 3). SORT(3,2) is NOT determined: known window 13..27 (data/machine/small_cases.json; the SAT encoding at (3,2) has ~4096 rows x ~13+ gates x C(wires,2) pairs, i.e. tens of millions of clauses, so it was not attempted); 3*CMP(2) = 15, and the known lower bound 13 only gives K <= 2, the best known upper bound 27 is far above 15.
2. (b) Every optimal (3,1) sorter (all 12, exhaustive) has NO wire equal to [k_i<=k_j] or [k_i<k_j] (up to complement) for any of the 3 pairs: 0 of 3 pairs covered, in every circuit. So optimal sorters lack the comparisons for all pairs (they are AND/OR comparator-style: min = a&b&c, median, max).
3. (c) w = 2: in 165+228+400 sampled (2,2) sorters of size 9/10/11 (one pair) a full [a<=b] wire occurs in 4 of 400 size-11 circuits and in none of size 9/10; the top-bit-only comparison occurs in most, and 3 of 165 size-9 circuits have neither. In 800 sampled 3-key w=2 sorters (3-comparator networks of (2,2) boxes, sizes 27..33): full comparison for >=1 pair in 1 circuit (size 33, 1 pair), never all 3 pairs; no sorter has comparisons for all three pairs.
4. Verdict: the "sorter contains the three comparisons" picture is false at (3,1) for every optimum and false for all sampled (3,2) sorters of size 27..33; this does not refute NoShare3Open (a lower bound on size, not on contents) and (3,2) optimum is unknown, so no new proved K beyond K=0 at (3,1) and K<=2 at (3,2).

## Conventions
Wires are truth tables over all 2^(nw) inputs, compared up to complement. Comparison classes for a pair (i<j) and prefix length t (top t bits): LE_t = [k_i<=k_j], LT_t = [k_i<k_j]; their complements are LT/LE of the swapped pair, so these two classes cover all four of [<=],[<],[>=],[>] in either order. "full" = t = w; "prefix" = t < w (only w=2: top bit). Gates only (inputs are never comparisons for w>=1 except trivially none). Sorted order = Defs `Sorts` (outputs = sorted keys ascending, key 0 smallest).

## (a) Exact sizes
| (n,w) | SORT | 3*CMP(w) | note |
|---|---|---|---|
| (3,1) | 6 (exact) | 3 | UNSAT at 3,4,5 (plain encoding extra=0, <1 s each) |
| (3,2) | 13..27 | 15 | unknown; 27 = 3 sorters-boxes of 9 gates |

Implied K: NoShare3Open K needs SORT >= 3*CMP - K; at (3,1) K=0 holds with slack 3; at (3,2) provable only K >= 2 (from 13 >= 15-2).

## (b) Optimal (3,1) sorters
`enum31.py`: exhaustive enumeration with blocking clauses over ordered gate-function tuples: 12 circuits, 6 distinct function sets. Coverage (pairs with full cmp, pairs with prefix cmp) = (0,0) for all 12. Example (wires 0,1,2 = a,b,c; gate g is wire 3+g; tt order f00,f01,f10,f11; outputs [min, med, max] = wires 7,8,6):
```
w3 = AND(b,c)   w4 = OR(b,c)   w5 = AND(a,w4)   w6 = OR(a,w4)=max
w7 = AND(w3,w5)=min   w8 = OR(w3,w5)=median
```
No wire is [a<=b], [a<b], [a<=c], [a<c], [b<=c], [b<c] (or complements). Hence "an optimal sorter lacks at least one pair's comparison" is true here for all three pairs.

## (c) w = 2
`gen22.py` (SAT struct enumeration, 110 s caps; 9 = the 165 samples of data/experiments), `cov22.py`, `compose32.py 800`.
| (2,2) size | circuits | distinct fn sets | (full,prefix) pairs: counts |
|---|---|---|---|
| 9 (opt) | 165 | 9 | (0,1):162, (0,0):3 |
| 10 | 228 | 55 | (0,1):214, (0,0):14 |
| 11 | 400 | 82 | (0,1):390, (0,0):6, (1,1):4 |

(Samples are time-capped, not exhaustive.) 3-key w=2: sorters = 3-comparator sorting networks (all 6 shapes) with boxes drawn from the samples above (sizes 27-33; 27 = known best). Results (full,prefix) over the three pairs: size 27: (0,1):96, (0,0):3; 28: 95/1; 29: 202/8; 30: 202/6; 31: 94/2; 33: (0,1):89, (0,0):1, (1,1):1. "(0,1)" = one pair (the first compared) has the top-bit comparison, none full. Examples are in `examples_3_2.json` (net, circuit, coverage); e.g. size 27 with coverage (0,0) = network (1,2),(0,1),(1,2) with 9-gate boxes lacking even the top-bit comparison.
Caveat: only network-of-boxes sorters were sampled at (3,2); general non-network 27-gate-or-smaller sorters (if any exist) were not searched.

Files: cmpcheck.py (truth tables, comparison classes, coverage), enum31.py, gen22.py, cov22.py, compose32.py; data: sorters_3_1.json, sorters_2_2.json, examples_3_2.json.
