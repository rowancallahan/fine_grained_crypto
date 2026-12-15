# Checker lowering: results (B2 basis, keys w ≥ 2)

## Runs (1200 s SAT timeout each, cadical153)
| query | result |
|---|---|
| COMPARE(4) = [a≤b], s=12 | TIMEOUT |
| COMPARE(4), s=11 | TIMEOUT |
| CHECK(3,2), s=8 | TIMEOUT (bounds stay [8,9]) |
| CHECK(3,3) window resynthesis | 19, unchanged |
| CHECK(4,3) window resynthesis | 29, unchanged |

COMPARE(2)=5, COMPARE(3)=9 exact; COMPARE(4) ∈ [7,13] (13 = 4w−3, matches Sergeev's CMP_n ≤ 4n−3).

## (b) CHECK(n,w) vs (n−1)·COMPARE(w) + (n−2)
- Upper: CHECK(n,w) ≤ (n−1)·COMPARE(w) + (n−2) (AND chain). Proved trivially.
- Lower: CHECK(n,w) ≥ COMPARE(w): fix keys 3..n to 2^w−1; constant propagation does not add gates.
- w=2: strict sharing exists. CHECK(3,2) ≤ 9 < 11, CHECK(4,2) ≤ 15 < 17 (CheckerTwo, 5n−5−n%2).
- w=3: no sharing found. CHECK(3,3)=19=2·9+1 and CHECK(4,3)=29=3·9+2 are upper bounds only; resynthesis found nothing smaller. Not a proof of no sharing.
- NAND basis: only the AND chain gets cheaper, not the comparators.

## (c) SORT(2,w) vs COMPARE(w)
Provable now:
1. COMPARE(w) ≤ SORT(2,w) + 2w − 1, because x ≤ y iff min = x (w XNOR + (w−1) AND). So SORT(2,w) ≥ COMPARE(w) − (2w−1). This is weak.
2. SORT(2,w) ≥ 2w: the 2w outputs are distinct functions, none a literal or a constant, so their output gates are distinct.

Data for X = SORT(2,w) − COMPARE(w):
| w | SORT(2,w) | COMPARE(w) | X |
|---|---|---|---|
| 2 | 9 | 5 | 4 exactly |
| 3 | [12,17] | 9 | [3,8] |
| 4 | [16,24] | [7,13] | [3,17] |

Obstacle: a sorter does not have to compute the comparison bit as a wire, so "compare gates + move gates" does not follow from gate counting. A proof would need either (i) a restriction that forces a wire equal to [x≤y] (or its complement) to exist, or (ii) a direct elimination argument showing each pair (min_i, max_i) for i < w−1 costs ≥ 2 gates not shared with the comparison cone. Candidate statement for the k2 lead: SORT(2,w) ≥ COMPARE(w) + 2(w−1). It matches w=2 (gap 4 > 2) and is not refuted at w=3,4.
