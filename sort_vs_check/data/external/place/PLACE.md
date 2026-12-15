# PLACE(n,w): sorting with an oracle for the index permutation

**Plain summary**
1. PLACE(n,w) = route n w-bit keys into sorted order, given the sorting permutation as advice (E1 ranks, E2 one-hot, E3 pairwise bits). Valid: SORT >= PLACE_E for every encoding E. Every promise row is a (keys, unique stable permutation) pair, so there are only 2^(nw) rows.
2. n=3 (data/proved): the route is NOT dead at w=1 and is not alive at w>=2 either. PLACE(3,1) = 4 (E1,E2) or 5 (E3) > checker 3 (exact SAT, UNSAT below). PLACE(3,2) >= 9 (checker 11) and the best circuit I have is 22 = 12w-2, versus checker 8w-5. No PLACE circuit <= 8w-5 exists in my data, and none is likely: routing needs >= 9 gates per bit-slice (SAT, promise-free) against the checker's 8 per bit. A proof that PLACE(3,w) > 8w-5 for all w is NOT obtained (needs direct-sum across bit-slices; the promise might share work).
3. n=2: PLACE(2,w) <= 4w-2 (verified, not the 3w+O(1) of the brief: a conditional swap is 4 gates per bit, d=a^b, t=s&d, a^t, b^t; the top bit is 2). Exact: 2, 6, >=9 at w=1,2,3, i.e. one above the checker 4w-3 at w=1,2 and level at w=3 (bound only). The known sorter bound 4w is stronger than anything PLACE(2,w) <= 4w-2 can give, so for n=2 the route is dead.
4. Encoding choice changes PLACE only by an additive term independent of w (conversion between encodings is a function of the advice alone), so it cannot change the slope in w. The hardest encoding is not a lever.
5. Index-holding hypothesis (data): in every verified 3-key sorter at w>=3 there are 3 wires separating all 6 permutations on distinct keys, and the min wire-cut between the top w-1 bits and the lowest-bit outputs is 3 (w=3,4) against 3(w-1) trivial: the bottleneck is ~ceil(log2 3!), constant in w. At 4 keys w=3 it is 5 = ceil(log2 4!) against 8. The w=2 optimal 27-gate sorters hold no such 3 wires (min 5). A provable dichotomy is not available; see the last section.

Labels: **proved** = exact SAT/UNSAT with don't-cares or explicit verified circuit; **data**; **argued**; **fails**.

## 1. Encodings and promise (definition)
Keys x_i (w bits), advice A(pi). Promise: pi sorts x with ties broken by index (stable), so each x has exactly one advice; off-promise rows are don't-cares. Output: the sorted keys. E1: rank of each key in ceil(log2 n) bits (n=3: 6 advice wires; n=2: 2 wires, redundant). E2: one-hot P[i][r] (n=3: 9). E3: c_ij=[x_i>x_j], i<j (n=3: 3 wires, 6 of 8 patterns valid). `place.py` builds rows/targets and calls the exact B2 SAT synthesiser `data/machine/exact.py` (the repo's encoder: Knuth/KKY, normalised, symmetry breaking), timeout 120 s per call.

Discussion (argued, simple): if E, E' both determine pi, PLACE_E and PLACE_E' differ by at most the cost of a map from advice to advice, which does not touch the data bits, hence an additive c(n), independent of w. So "easiest encoding" cannot make PLACE trivially cheap in the slope. A lower bound for the encoding with MORE advice wires (E2) is weaker in principle (more freedom) but data below show E1=E2 at all computed points and E3 >= E1 (harder by 1 at w=1). The comparison-bit encoding E3 is the natural one for a sorter that computes comparisons.

## 2. Exact SAT (data = proved at the stated sizes; stable promise, don't-cares off promise)
Minimum gate counts; `UNSAT <= s` means no circuit with s gates exists; logs in `logs/p_*.log`, circuits in `circuits/`.

| PLACE | E1 | E2 | E3 | checker | known sorter LB |
|---|---|---|---|---|---|
| (2,1) | 2 | 2 | 2 | 1 | 2 (sorter) |
| (2,2) | 6 | 6 | 6 | 5 | |
| (2,3) | >=9 (UNSAT 8; s=9 timeout) | >=9 | >=9 | 9 | |
| (3,1) | 4 | 4 | 5 | 3 | |
| (3,2) | >=9 (UNSAT 8; s=9 timeout) | >=9 (UNSAT 8) | >=9 | 11 | |

- (2,1),(2,2),(3,1) minima are proved exact (SAT at the minimum, UNSAT below, all three encodings). Gain over the checker: PLACE(3,1)-3 = 1 (E1,E2), 2 (E3); PLACE(2,2)-5 = 1.
- Lower bounds at (2,3),(3,2) are exact UNSAT up to 8 gates; the 2-minute cap was hit at s=9 (unknown, not a result).
- SAT is poor at finding upper bounds beyond ~10 gates here (it timed out on the 12-gate promise-free route that is known to exist). Upper bounds below are explicit constructions.
- Promise-free routing (`route.py`, one data bit per key, advice = ANY permutation): ROUTE(2) = 4 for all encodings (proved); ROUTE(3) >= 9 for E1, E2, E3 (UNSAT at 8 gates, 53-77 s), and a verified 12 (3 conditional swaps). A per-slice bound of 9 > 8 is the best evidence that PLACE(3,w) slope exceeds the checker slope 8, but PLACE has the promise and the slices share advice, so PLACE(3,w) >= w*ROUTE(3) is not proved (**argued, not proved**).

## 3. Upper bounds (proved: explicit circuits, verified on every promise row, `construct.py`)
- PLACE(2,w) <= 4w-2, all of E1,E2,E3, w=1..5 (top bit AND/OR = 2 gates, other bits one conditional swap = 4). Matches exact at w=1,2. Not 3w+O(1): the swap needs d=a^b, which a comparator would share but a pure router does not.
- PLACE(3,w) <= 12w-2 with E3: swap(x1,x2) by c12; swap(max12,x3) by s2 = c12?c13:c23; swap(min12,z2) by s3 = c13&c23 (4 gates of control, 3 swaps x 4 gates per lower bit, 6 gates for the top bit), w=1..4: 10, 22, 34, 46. Checker 8w-5 is 3, 11, 19, 27. Tricks tried by hand and not better: one-hot AND-OR (15 per bit), selection x1^u2(x1^x2)^u3(x1^x3) (14), median = x1^x2^x3^min^max (13). So the answer to "can I get <= 8w-5" is: **no, not by any construction found; best 12w-2**; the exact w=1 value (4 vs 3) shows it fails at w=1.
- General n (argued): Benes-style network, n log2 n - n + 1 switches each 4 gates/bit, about 4 n log2 n per bit, versus checker ~ 4n per bit. This only exceeds the checker if a matching LOWER bound holds; routing lower bounds of the form n log n per bit are far beyond known B2 gate-elimination bounds.

## 4. Lower bounds for general PLACE(n,w)
- Fixing the advice to a constant permutation makes every output a wire (cost 0): **fails** as a restriction argument; the advice must vary.
- Trivial: every output bit depends on the advice, so it is a gate; size >= n*w (slope 1). **proved**, c=1.
- Gate elimination for slope c>1: each data bit x_ij must influence n different output positions under different advice values, which suggests fan-out >= 2 and cost >= 2 per data bit (multiplexer-like). I do not have a proof: the usual proofs for multiplexers use the data/select structure of one function; here n^w interacting outputs share only the advice, and the sorting promise couples slices. **argued, not proved**: c >= 2. The SAT evidence per slice is 9/3 = 3 gates per data bit for n=3 promise-free (ROUTE), 4/2 = 2 for n=2.
- Verdict for item (4): PLACE exceeds the checker **provably only at w=1 (n=3: 4 vs 3; n=2: w=1,2: 2 vs 1, 6 vs 5)**; in data/constructions it is far above the checker (12w-2 vs 8w-5, 4w-2 vs 4w-3); for general (n,w) it exceeds the checker **not provably**. And for any n,w this does not improve the sorter lower bounds already proved (4w at n=2, 7w-1 at n=3), because PLACE <= 4w-2 (n=2) already sits below 4w, and 12w-2 is only an upper bound for PLACE.

## 5. Index-holding hypothesis (data first)
Hypothesis: when w > log2 n a good sorter holds each key's index/rank internally. Scripts: `index_hold.py` (pool loader from `comparisons/cmplib.py`, all verified circuits: B2 best/population/newupper, NAND, comparator-network families `batcher`/`insertion`/`BASE`), results in `index_hold_*.json` and `logs/ih_*.log`.

Tests per circuit: (a) rank-indicator wires [rank_t(k_i)=r] (stable ranks on the top t bits, up to complement), on all inputs and on inputs with distinct prefixes; (b) the smallest k such that k live gate wires jointly separate the n! sorting permutations on distinct-key inputs; (c) the minimum vertex cut between the top w-1 key bits (all keys) and the lowest-bit outputs (output wires themselves not cuttable), versus the trivial cut n(w-1).

| circuit class | (a) rank wires | (b) min separating wires | (c) cut / trivial |
|---|---|---|---|
| (3,2) best B2, 27 gates (6 of them) | 0 (distinct domain) | 5 (not 3: no index held) | 3 / 3 |
| (3,2) 33-gate and larger B2 (89 of 107 circuits overall) | 0-2 | 3 | 3 / 3 |
| (3,2) comparator networks (NAND, 57-100) | some | 3 (one with 5) | 3 / 3 |
| (3,3) B2 50, 51, 54, ... (101 of 102 circuits) | 2 wires equal rank indicators on distinct keys at prefix t=2 and t=3 | 3 | 3 / 6 (96 of 102; 6 have 4) |
| (3,4) B2 72 (two circuits), NAND 110-215 | 2 at t=2,3,4 | 3 | 3 / 9 (4 for two NAND) |
| (4,2) B2 45 | 0 | >5 (not found up to 5) | 4 / 4 |
| (4,3) B2 85, NAND 122-322 | 0 (best) | not run | 5 / 8 (best 85: 5; others 4-8) |

Reading (data): (1) At w>=3 every circuit but one separates the 6 permutations with exactly 3 wires (the information minimum, 2^3 >= 6), including plain comparator networks, so the sorters do hold the index (as comparison-type wires), and the best B2 ones contain wires equal to rank indicators on distinct keys. At w=2 the optimal 27-gate sorters do not (5 wires needed): consistent with w=2 not exceeding log2 n! enough to pay for it. (2) The cut between the top w-1 bits and the low-bit outputs is 3 at n=3 for w=3 and 4 (trivial 6, 9), 5 at n=4, w=3 (trivial 8): i.e. ceil(log2 n!), not growing with w. So the information passing from the key prefix to the lowest bits is a permutation-sized bottleneck, not a w-sized one. The 4-key (a) test is empty even for the best sorters: rank indicators at n=4 are never single wires (rank is not one comparison), the cut of 5 is about the number of bits, not their meaning.
Caveats: the cut statistic is for the given circuits; a cut value is a function of low bits too. The pool is heuristic (annealed/enumerated), so "no index-free circuit exists" is not shown.

Is an index-holding dichotomy provable? **Not as stated (argued).** A true statement: if a circuit has a vertex cut C of k wires separating the top w-1 bits from the lowest-bit outputs, and the values of C depend only on the top bits, then gates before and after C are disjoint, so size >= cost(before C) + cost(after C), and the after-part is a PLACE-type problem with an advice encoding of k wires on the lowest slice (plus the other slices). That requires (i) C functions of top bits only (not forced: cut wires may mix low bits, as in the data circuits), (ii) a lower bound on cost(before), the index-computation (comparator-checker-like, around 4w-ish per comparison: unproved as an exact count; the sorter bounds already proved are the only real input), (iii) PLACE lower bounds with slope > checker slope, which is item 4 (not obtained). The non-index branch (cut wide, ~w wires) would need: a gate-elimination argument that a wide cut costs at least w - ceil(log2 n!) extra wires times a constant, i.e. that carrying prefix information through more than a permutation's worth of wires is forced to cost more than holding the index; I have no argument, and the circuits in the pool have no wide cut at w>=3 to learn from. The sorter families at w>=3 all hold the index, which is data for the hypothesis, not a proof.

## Files
`place.py` (problem builder + exact SAT), `route.py` (promise-free per-slice), `construct.py` (explicit PLACE(2,w), PLACE(3,w), verified), `index_hold.py` (section 5), `circuits/` (SAT-found minimal circuits), `logs/`, `index_hold_*.json`.
