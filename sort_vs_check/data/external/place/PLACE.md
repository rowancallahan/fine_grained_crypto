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

## 6. Growth in n (per-bit-slice routing cost)
Scripts: `slice.py` (exact SAT for the one-bit slice, E1 ranks, modes `free` / `cons`), `benes.py` (Waksman-style network, brute-force rearrangeability check for n<=8, cost table, comparator-network check for the consistent slice). Logs `logs/sl_*.log`. 2-minute cap per SAT call; TIMEOUT = unknown.

**Which slice is relevant.** PLACE(n,w), w>=2, is a stack of w one-bit slices sharing the advice. For a slice at bit j, keys that already differ in the higher bits are in a fixed relative order, but their bit j is arbitrary: this part is the promise-free routing slice (`free`: any data bits, advice any permutation, 4 at n=2, >=9 at n=3). Keys whose higher bits tie are ordered by bit j (then index): within each tie group the data are nondecreasing in pi-order. If ALL higher bits tie (e.g. the top slice) the data must be nondecreasing in pi-order (`cons`) and the slice is sorting n bits, i.e. a function of the popcount that does not need the advice (2 gates per comparator of a bit-sorting network). So `cons` is the top-bit/all-tied slice and is cheap; `free` is the slice at lower bits when the prefixes are distinct, which is what grows the cost: PLACE's per-bit cost is governed by `free` (a general promise row mixes tie groups, between the two).

| n | `free` slice (promise-free in data, advice = permutation) | `cons` slice (data sorted in pi-order) | Waksman net (4/switch) | one-hot AND-XOR n(2n-1) | binary mux tree 3n(n-1) |
|---|---|---|---|---|---|
| 2 | **4 exact** | **2 exact** (UNSAT 1) | 4 (1 sw) | 6 | 6 |
| 3 | **>=9 (UNSAT 8; 9,10,11 TIMEOUT with cadical, glucose4, maplechrono at 120 s each), <=12** | **6 exact** (UNSAT 5) | 12 (3 sw) | 15 | 18 |
| 4 | >=9 (UNSAT 8, 46 s; s=9 TIMEOUT), <=20 | >=9 (UNSAT 8, 104 s; s=9 TIMEOUT), <=10 (5-comparator net) | 20 (5 sw) | 28 | 36 |
| 5 | not run (SAT infeasible at this size), <=32 | <=18 (9 comparators, verified) | 32 (8 sw) | 45 | 60 |
| 6 | <=44 | <=24 (12 comparators, optimal count) | 44 (11 sw) | 66 | 90 |
| 7 | <=56 | <=32 (16) | 56 (14 sw) | 91 | 126 |
| 8 | <=68 | <=38 (19) | 68 (17 sw) | 120 | 168 |

n=3 tightening: the answer to "9, 10, 11, or 12?" is unchanged, **9 <= ROUTE(3) <= 12**, unknown in between at the 2-minute cap (three solvers). I did not find an 11-gate circuit and could not refute one. n=4 lower bound is only 9, vacuous against the per-key ratio (4 per key at n=4 would be 16).

Network facts (**proved**, verified): the recursion W(n) = W(ceil(n/2)) + W(floor(n/2)) + n - 1 (Waksman: last output switch omitted for even n) realises all n! permutations for n = 2..8 (brute force over all switch settings; `benes.py`); W = 1, 3, 5, 8, 11, 14, 17. A conditional swap costs 4 gates per bit (d = a^b, t = s&d, a^t, b^t), so a slice is <= 4 W(n). The control (switch bits from the ranks) is computed once and is **not** included: it is amortised over w and is a function of the advice only (the looping algorithm; cost not quantified here, polynomial in n, independent of w).

Per-key, per-bit cost (slice cost / n), with log2 n for comparison:

| n | log2 n | Waksman slice/n (amortised, control excluded) | exact/LB per key (`free`) | one-hot slice/n | ratio Waksman/log2 n |
|---|---|---|---|---|---|
| 2 | 1.00 | 2.00 | 2.00 (exact) | 3.0 | 2.00 |
| 3 | 1.58 | 4.00 | >=3.00 | 5.0 | 2.52 |
| 4 | 2.00 | 5.00 | >=2.25 | 7.0 | 2.50 |
| 5 | 2.32 | 6.40 | n/a | 9.0 | 2.76 |
| 6 | 2.58 | 7.33 | n/a | 11.0 | 2.84 |
| 7 | 2.81 | 8.00 | n/a | 13.0 | 2.85 |
| 8 | 3.00 | 8.50 | n/a | 15.0 | 2.83 |

The Waksman per-key cost 4 W(n)/n = 4(log2 n - 1 + 1/n)-ish grows like 4 log2 n - O(1), with ratio to log2 n around 2.5-2.9 (tending to 4); one-hot and mux-tree are linear in n per key (2n-1 and 3(n-1)) and lose to the network from n=4. No SAT-found circuit beat these (SAT found none for the free slice above n=3, where it reproduces 4 at n=2). The amortised and per-slice numbers coincide up to the one-time control, since each slice is independent given the control wires; "amortised" means w -> infinity with the control term dropped.

**Lower bounds per slice (what is provable).**
- **proved**: slice >= n (every output is a distinct non-input gate, since out_r = x_{order[r]} varies with the advice). Exact data: 4 (n=2), >=9 (n=3), >=9 (n=4): SAT bounds are weak beyond n=3 because the encoding does not scale (a timeout at s=9 for n=3).
- **argued, not proved**: >= 2n-ish by gate elimination: every data bit must reach all n outputs under different advice, so it needs fan-out >= 2 or a multiplexer-like structure; standard multiplexer proofs give constants 2-3 per data bit, linear, not n log n. The data point 9 = 3n at n=3 and 4 = 2n at n=2 is consistent with c per key of 2 to 3 for small n.
- **open**: an n log n per slice (or per w-slice amortised) lower bound for permutation routing by general B2 circuits is not known to me; the Omega(n log n) results (Pippenger-Yao shifting graphs, Beneš rearrangeability counts) are for switching networks where gates only copy/select, not B2 gates, and no such bound is derived here. Counting does not apply directly: for a FIXED advice the circuit degenerates into wires (cost 0), so the bound must come from the circuit being universal over the n! advice values, and a counting argument gives only log2(n!) ~ n log n advice bits to be read, i.e. >= n log n / 2 gates reading them (each gate reads <= 2 inputs) once, which is a bound on the CONTROL, shared by all w slices, and is not a per-slice bound. Hence the amortised per-bit-per-key lower bound is only a constant (about 2-3), while the upper bound grows like log n.
- Consistent-data slice (`cons`): <= 2 C(n) per slice with C(n) the optimal comparator count (1, 3, 5, 9, 12, 16, 19), which is ~ n log n comparators for the AKS-type asymptotics in theory and 2 C(n)/n = 1, 2, 2.5, 3.6, 4, 4.6, 4.75 per key in practice; exact 2 and 6 at n=2,3. This is cheaper than the free slice (4, >=9) and independent of the advice, so it is not the slice that drives PLACE's slope. In a real PLACE row both kinds occur in the same slice (tie groups), and the sound promise-free upper bound for the slice is the free one.

**Verdict: unknown (between flat and log n).** Upper bound: per key per bit cost grows like 4 log2 n (Waksman, ratio to log2 n about 2.5-2.9 for n = 3..8, with the n^2 decoder+mux constructions strictly worse, linear in n per key). Lower bound: only a constant per key (>= ~2-3 argued, 9/3 = 3 at n=3), and no growth in n can be proved or seen in SAT data at n <= 4 (3 at n=3 versus >=2.25 at n=4, bounds too weak to distinguish). It does not grow like n per key: the Waksman construction caps it at O(log n). Whether the true amortised cost is Theta(log n) (a routing lower bound for B2 circuits that is stronger than anything known) or O(1) (a cheap routing circuit with shared control; none found, SAT shows none at n<=3 below 9 per slice, i.e. 3 per key at n=3 versus 2 per key at n=2) remains open.
