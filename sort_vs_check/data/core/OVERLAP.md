# Overlap of sorting jobs (machine lead)

Measure:
- N = minimum number of non-trivial classes up to complement, which equals the minimum number of B2 gates when outputs are needed only up to complement and literals are free.
- Exact values come from `jobs_sat.py`: ascending sizes, a size counts as refuted only if every smaller size was refuted, and there are no timeouts below the value reported.
- Logs are in `out_n_w_jobs.log`.
- Jobs on keys a, b, c (MSB first):
  - `cmp01` = [a ≤ b];
  - `ord` = the three pairwise ≤ bits;
  - `minw` / `medw` / `maxw` = the w bits of the sorted min / median / max key;
  - `sort` = all sorted bits;
  - `move` = sorted bits given the pairwise ≤ bits as extra inputs (a promise problem: the oracle is correct).

Sharing σ(A,B) = cost(A) + cost(B) − cost(A and B in one family). For order versus move, "both together" is the sorter: σ(order, move) = cost(ord) + cost(move) − cost(sort).

## 1. Exact job costs and σ

**Two keys:**

| job | w=1 | w=2 | w=3 |
|---|---|---|---|
| cmp | 1 | 5 | 9 (data/compare; ≥ 8 in this run) |
| min word | 1 | 6 | ≥ 9 |
| max word | 1 | 6 | ≥ 9 |
| move (given cmp bit) | 2 | 6 | ≥ 10 (upper 10 = 2 + 4·2) |
| sort | 2 | 9 | [12, 17] |
| cmp + min / cmp + max | 2 / 2 | 8 / 8 | ≥ 9 / – |
| cmp + sort | – | **10** | – |
| **σ(order, move)** | 1 + 2 − 2 = **1** | 5 + 6 − 9 = **2** | 9 + 10 − SORT ∈ [2, 7] (if move = 10) |
| σ(cmp, min) | 0 | 3 | ? |

**Three keys:**

| job | w=1 | w=2 |
|---|---|---|
| cmp01 | 1 | 5 |
| ord | 3 | ≥ 9 (stopped at 8 UNSAT) |
| min / med / max | 2 / 4 / 2 | ≥ 8 each |
| move | 5 | ≥ 10 (place3.md) |
| sort | 6 | [14, 27] |
| min+max, min+med, med+max | 4, 5, 5 | – |
| ord + min / med / max | 5 / 6 / 5 | – |
| ord + sort | **8** | – |
| cmp01 + sort | **7** | – |
| **σ(order, move)** | 3 + 5 − 6 = **2** | – |
| σ(min, max) / σ(min, med) / σ(med, max) | 0 / 1 / 1 | – |
| σ(ord, min) / σ(ord, med) / σ(ord, max) | 0 / 1 / 0 | – |

Notable:
- A sorter does NOT give the order bits for free. At three keys, w=1: ord + sort = 8 = sort + 2. At two keys, w=2: cmp + sort = 10 = sort + 1.
- Optimal sorters therefore never contain the comparison bits as wires (consistent with O5).

## 2. Cone-based sharing on the best circuits (`overlap_cone.py`; definitions as in JOBS.md §4)

For every index set I (k wires that determine the permutation): shared(I) = |O(I) ∩ M(I)|.

| circuit | w | gates | k | index sets | shared min..max |
|---|---|---|---|---|---|
| machine/sort_3_2 | 2 | 27 | 5 | 22 | 3 .. 18 |
| newupper circ_3_3_N50 | 3 | 50 | 3 | 1 | 11 |
| machine/sort_3_3 | 3 | 51 | 3 | 1 | 20 |
| machine/sort_3_4 | 4 | 72 | 3 | 1 | 28 |

**Which classes are shared** (for the index set of minimum |O|; "levels" are the bit positions in the gate's support, 0 = MSB; "pair xor j" = exactly a_j ⊕ b_j for two keys):

| circuit | level-0 only | levels {0,1} | {0,1,2} | {0,..,3} | pair xors |
|---|---|---|---|---|---|
| sort_3_2 (w=2) | 3 | – | – | – | 0 |
| N50 (w=3) | 4 | 5 | – | – | 2 (levels 0, 1) |
| sort_3_3 (w=3) | 6 | 7 | 5 | – | 2 (levels 1, 2) |
| sort_3_4 (w=4) | 6 | 7 | 7 | 5 | 3 (levels 1, 2, 3) |

Grouping each shared gate by the deepest bit level it reaches (sort_3_4): level 0: 6; level 1: 7+1 = 8; level 2: 7+1 = 8; level 3: 5+1 = 6.

Readings:
- **Shared per bit level is bounded by a constant (≤ 8) in all data.** The comparator-network family gives shared = 8w − 4 at w = 3, 4 (20, 28). It is the same circuit family per level, so this is a fit to the construction, not a measured worst case.
- **The pair XORs a_j ⊕ b_j are only 1 shared gate per level** in these circuits (2–3 in total). Most shared gates are carry/equality-chain gates whose support spans several levels: the comparator's prefix chain, reused by the moves.
- The smaller circuit N50 shares only 11 at w = 3 (4 + 5 + 2), so sharing depends strongly on the circuit. At w=2 the best sorter's minimum is 3 (all top-level gates), while other index sets on the same circuit reach 18.

## 3. Fit and lemma

- **Exact σ(order, move):**
  - two keys: 1 at w=1, 2 at w=2;
  - three keys: 2 at w=1;
  - no exact w ≥ 2 value for three keys (SAT out of reach, O8).
- **Cone-based shared on best circuits:** 3 at w=2 (min over index sets), 11–20 at w=3, 28 at w=4. Best linear fit to the comparator network: 8w − 4. The minimum over circuits seen: 3, 11, —, 28.
- **Tightest supported statement, data only, not proved:** the per-bit-level shared count is ≤ 8 on every circuit examined. So shared ≤ 8w + O(1) over the measured circuits; the smallest case where per-level sharing reaches 8 is sort_3_4, levels 1 and 2.
  - JOBS.md's σ = 3w + 1 is the sharing implied by the best *job* constructions (J4 + J5 − SORT). It is smaller than the cone-based 8w − 4 because the cone measure counts every gate on a comparator's prefix chain that the move also reads.
- **Smallest "cannot overlap" fact the data supports:** "the sorter does not contain the order bits." Computing the order bits together with a sorter always costs extra:
  - ord + sort = sort + 2 (3 keys, w=1);
  - cmp + sort = sort + 1 (2 keys, w=2).
  - As a lemma candidate: cost(sort + cmp) ≥ cost(sort) + 1 for all w, i.e. an optimal sorter contains no wire equal to a comparison bit. It is exact at (2,1), (2,2), (3,1). At (2,1): sort = 2 = {a∧b, a∨b}, and a ≤ b, i.e. ¬a∨b, is not among them; cmp + sort = 3 (not run separately; obvious).
