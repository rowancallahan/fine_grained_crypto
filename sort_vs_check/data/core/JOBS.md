# Job cost table, three keys of width w, B2 model

Gates = circuit size (every B2 gate counts, negation free). N = number of non-trivial classes up to complement
(`Threshold.N`, the repo's family count; `SortFamBound n w B` says every straight-line family containing the sorter
outputs has `N >= B`; `N S <= #gates`, so an N lower bound is a gate lower bound, and in every optimal/best circuit
measured here all gates are distinct classes, N = size: 27, 50, 72 at w = 2, 3, 4, `jobs.py`).
Labels: **Lean** = proved in `SortVsCheck/JobCosts.lean` (aliases/new) or the file named; **SAT** = exact B2 synthesis
(`data/machine/exact.py`, 2-minute cap, TIMEOUT = unknown, logs `jobs_logs/`, driver `jobs_sat.py`); **constr** = explicit
verified circuit, not in Lean; **open** = named Prop.
The w = 32 column is the formula evaluated at w = 32 (lower / upper).

## 1. Table

| job | best lower bound (Lean name, file:line) | best upper bound (construction, where) | exact small w | w = 32 (lo / up) |
|---|---|---|---|---|
| **J1** `[a=b]` | `2w-1`: `JobCosts.eq_size_ge` (JobCosts.lean:99), all 2w inputs essential | `2w-1`: `JobCosts.eq_upper` (:158), XNOR layer + AND chain; `eq_exact` (:169) | SAT 1, 3, 5 at w = 1, 2, 3 | **63 / 63** |
| **J2** `[a<=b]` / `[a<b]` | `2w-1`: `cmpLowerOpen_two_mul_sub_one` (CompareProps.lean:71); `4w-3` at w=1,2: `cmpLowerAt_four_one/two` (:81, :85); `3w-1` in U2 only: `U2.checker_size_ge_u2` (ComparatorU2.lean:582) | `4w-3`: `cmp_upper` (CompareProps.lean:65) via `exists_checker_B2` | exact 1, 5 (Lean + SAT); w=3 unknown (7,8,9 timeout; COMPARE.md); `[a<b]` = 5 at w=2 (SAT) | 63 / 125 |
| **J3** sortedness of 3 keys | `3w-1`: `checker_size_ge` (CheckerLower.lean:135); w=1: 3 (`one_bit_checker_three`, :354) | `8w-5`: `exists_checker_B2` (Checker.lean:220), n=3; w=2: 9 (`CheckerTwo.exists_checker_B2_two`, CheckerTwo.lean:120) | 3 at w=1 (Lean); w=2 in [8, 9] (data/machine/bounds.json) | 95 / 251 |
| **J4** order type (6 outcomes) | any 3-wire code, any decoding: `3w-3`: `order_size_ge_essential` (JobCosts.lean:355), `orderCodeLower_essential` (:365). E3 code also `>= J2`: `order3_to_cmp` (:277), `order3_size_ge_cmp` (:289); `>=5` at w=2: `order3_size_ge_two` (:295) | `3(4w-3) = 12w-9`: three comparators (E3 = the three bits `[a<=b],[a<=c],[b<=c]`); no sharing found | E3: 3 at w=1 (SAT); w=2: in [9, 15] (UNSAT <= 8, s=9 timeout; 15 = 3 comparators). E1 (ranks, includes encoder): 8, >= 11; E2 (one-hot): 9, >= 14 | 93 / 375 |
| **J5** MOVE given the oracle (PLACE(3,w), rank advice) | Lean: nothing beyond trivial for n=3 (`Place3LowerOpen` open). Data: PLACE(3,1)=4 exact, PLACE(3,2) >= 10 (place3.md), per-slice ROUTE(3) >= 9. Neighbours in Lean: n=2: `place2_lower_width` `3(w-1)` (Place2.lean:496); n=2^b: `place_ge_mux'` `(2^b-1)t` (PlaceMux.lean:185); `sort_ge_place` (Place.lean:64) | `12w-2` (E3 advice: 3 conditional swaps, 4 gates per bit, `data/external/place/construct.py`, verified w=1..4: 10, 22, 34, 46); n=2: `4w-2` | 4 at w=1 (E1,E2; 5 for E3) | 0 (Lean) or 9 per slice (data) / 382 |
| **J6a** max only | `(n-1)w = 2w`: `Max.max_size_ge` (Max.lean:119); here `max_size_ge'` (JobCosts.lean:447) | `11w-12` (`elim`, dead flags, MAX.md); tournament `12w-6`; cone of the max outputs in `sort_3_32.json`: 596 | SAT (3,1)=2; (3,2) in [8,10] (min3 w=2 >= 8: UNSAT <= 7 here) | 64 / 340 |
| **J6b** min only | `2w`: `min_size_ge` (JobCosts.lean:435), new, same input-support argument | by symmetry `11w-12` (complement); cone of the min outputs in `sort_3_32.json`: 376 | SAT 2 at w=1; >= 8 at w=2 | 64 / 340 |
| **J6c** median only | `2w` argued (all 3w inputs essential, w outputs); not in Lean: `MedianLowerOpen` (:460) | cone of the middle outputs of `sort_3_32.json`: 596 (also `19w-10` = 598: sort2 `7w-4` + min2 + max2) | SAT 4 at w=1; >= 8 at w=2 (UNSAT <= 7, s=8 timeout) | 64 / 596 |
| **J7** full sort | `7w-1` (w >= 3): `three_key_size_best` (WeakNoShare.lean:57); `6w` (w >= 2): `three_key_size_6w` (:52). N: `SortFamBound 3 w (7w-1)` (`Nand.sortFamBound_three_seven`, Nand/Lower.lean:34) | `21w-12`: `data/machine/circuits/sort_3_32.json` = 660 (comparator network of 3 `(7w-4)` boxes); w=3: 50 (`NewUpper.sort33`, Tiny/NewUpper33.lean:135, Lean); w=2: 27; w=4: 72 | 6 at w=1; 27 at w=2 (best known) | 223 / 660 |

Reading: at w = 32 the gap between proved lower and best upper is 63/63 (J1), 63/125 (J2), 95/251 (J3), 93/375 (J4),
-/382 (J5), 64/340 (J6), 223/660 (J7). Only J1 is closed. J4 and J5 are each about 12w, J7 is about 21w: see section 3.

Extra SAT data this pass (`jobs_sat.py`, `jobs_logs/*.log`; UNSAT <= s means size > s, timeout at s means unknown):
eq: 1, 3, 5 (w=1,2,3, = 2w-1); lt w=2: 5; min2: 1 (w=1), 6 (w=2), w=3: >= 9, w=4: >= 9 (s=9 timeout; MAX.md upper 13, 20);
max2 w=3: >= 9; min3: 2 (w=1), >= 8 (w=2); med3: 4 (w=1), >= 8 (w=2); ORDER E3: 3 (w=1), >= 9 (w=2); E1 8 / >= 11; E2 9 / >= 14.

## 2. Precise statements (what each row means)

* J1 `EQ w x = [key0 = key1]`, `ComputesEQ`. J2 `ComputesLE` (CompareProps). `[a<b] = not [b<=a]`, same cost in B2 (the last gate absorbs
  the negation); not formalised.
* J4. `Order3 w x = (LE3 0 1, LE3 0 2, LE3 1 2)` (stable order type: ties broken by index, so 6 of 8 patterns occur).
  `DeterminesOrder w C`: two inputs with equal output wires of `C` have equal `Order3`. This is encoding-free: any code, any decoder.
  With `k` output wires `3w <= size + k` (every input bit is essential: if flipping one bit changes `Order3`, it changes the outputs).
  A code with k = 3 wires is the information minimum (6 types). With more wires the statement is vacuous (identity wires,
  size 0): so a lower bound for "any encoding" must bound k or charge a decoder. `OrderCodeLowerOpen L` is the open statement for k = 3.
  Reduction to J2 is proved only for the E3 encoding where the wire IS the comparison (`order3_to_cmp`: same size). For a general
  3-wire code `[a<=b]` is a 3-input function of the wires, cost <= a few gates, but a circuit-composition lemma is not in the repo.
* J5. `IsPlace b C`: on every input with the promise (ranks distinct, sort the keys) output the sorted keys. Encoding changes PLACE by
  an additive constant independent of w (PLACE.md section 1).
* J6. `ComputesMin`, `Max.ComputesMax`: output a key of minimal / maximal value. `ComputesMedian3`: output a key with another key
  below (or equal) and another above (or equal).

## 3. No-overlap target

Let J4(w), J5(w) be the exact B2 sizes (E3 order code, rank advice for PLACE) and SORT(w) the sorter size.
A sorter does both jobs, but not on disjoint gates: SORT >= max(J4', J5) is all that is proved (sorting contains PLACE,
`sorter_lower_of_place_lower`; `JobCosts.jobNoOverlap_trivial` is the formal form with sigma = L4).

**Target (open, `JobNoOverlapOpen L4 L5 sigma`)**: SORT(w) >= J4(w) + J5(w) - sigma(w), with sigma(w) the allowed sharing.
Full additivity (sigma = 0) is FALSE: per bit `a_j xor b_j` is used by the comparator (the mux chain reads `a xor b`) and by the
conditional swap (`d = a^b`, mask `s&d`, `a^t`, `b^t`). There are three pairs, so `sigma(w) >= 3w` is forced by the constructions.
Best known numbers: J4 <= 12w-9, J5 <= 12w-2, SORT <= 21w-12, so the sharing the best circuits realise is
`(12w-9)+(12w-2)-(21w-12) = 3w+1` (w=32: 97). So the sharp conjecture is `SORT >= J4 + J5 - (3w + O(1))`; with J4 = 12w-9 and
J5 = 12w-2 that would give SORT >= 21w-O(1), i.e. the 21w slope is optimal. Anything below `sigma = 3w + O(1)`, e.g. sigma = 4w,
is a weaker, possibly true statement; anything above (sigma = 6w) would contradict the constructions only if J4, J5 are exact.
Honest caveat: J4 and J5 lower bounds are far below their uppers (93 vs 375, 0 vs 382 at w=32), so the inequality cannot be
instantiated with proved numbers: the only proved instance is sigma = L4 (trivial).

## 4. Sharing measured on the best sorters (`jobs_share.py`, logs `jobs_logs/share_*.log`)

Definitions (on the output cone T, rows = inputs with three pairwise distinct keys, so the order type is a well-defined function
of the input): an **index set** I is a set of k gate wires whose joint value determines the sorting permutation (no value tuple occurs
for two permutations). `O(I)` = union of the cones of the wires of I (the "order" computation: everything needed to produce
I). `M(I)` = gates reachable backwards from the outputs WITHOUT entering a wire of I (I cut = advice): a PLACE-type circuit with
advice I. `shared = |O & M|` = gates used both by the order computation and by the move. Always `|T| = |O| + |M| - shared`.
Minimum k found: 5 at w=2 (as in PLACE.md section 5: no 3 wires), 3 at w=3, 4. Reported for the index set of minimum |O|
(other index sets: for w=2 the 22 five-wire sets have shared from 3 to 18).

| circuit | w | gates |T| | k | order cone |O| | move cone |M| | shared | order-only | move-only |
|---|---|---|---|---|---|---|---|---|
| machine/sort_3_2 | 2 | 27 | 5 | 10 | 20 | 3 | 7 | 17 |
| twokey/newupper circ_3_3_N50 (= `sort33`) | 3 | 50 | 3 | 28 | 33 | 11 | 17 | 22 |
| machine/sort_3_3 | 3 | 51 | 3 | 38 | 33 | 20 | 18 | 13 |
| machine/sort_3_4 | 4 | 72 | 3 | 55 | 45 | 28 | 27 | 17 |
| twokey/newupper circ_3_4_N72 | 4 | 72 | 3 | 55 | 45 | 28 | 27 | 17 |

Reading (data): (1) The 50-gate w=3 sorter looks like "3 comparators then route": order part 28 (three comparators cost 27),
move part 33 (the 12w-2 router is 34), shared 11 = 3w+2, matching the predicted `3w+1` from the arithmetic above. (2) At w=2 the
27-gate optimum has a cheap 5-wire order cone (10 gates) and a 20-gate move cone (PLACE(3,2) is >= 10, <= 22): sharing 3 only;
the circuit is far from "compare then route". (3) At w=4 the 72-gate circuits hold the index late (the three index wires are the
last gates of their blocks, O = 55 = 76% of T): sharing is 28 = 39% of T, much more than 3w+1 = 13. So sharing is not a fixed
`3w + c`: the optimal circuits interleave order and move; the order-cone measure is circuit dependent (the index set of
minimum |O| is the only one at w >= 3). (4) Total gates `|O| + |M|` exceeds `|T|` by 11, 20, 28 at w = 3, 3, 4: this is the
empirical sigma for these circuits: 11 (= 3w+2), 20, 28, all >= 3w+1.
Limits: the cut is defined per circuit; a better circuit may have no 3-wire index at all; w=1 has no 3 pairwise distinct keys
(distinct-key rows empty), so nothing is measured there.

## 5. Where to look

Lean `SortVsCheck/JobCosts.lean` (build: `lake build SortVsCheck.JobCosts`, no sorry/axiom; not imported by the root).
Scripts `jobs_sat.py` (exact synthesis of eq/lt/min/max/med/ORDER encodings), `jobs_share.py` (section 4).
Related data: `data/external/comparisons/COMPARE.md`, `data/external/place/PLACE.md`, `place3.md`, `data/max/MAX.md`, `data/machine/bounds.json`.

Note (main session): two leads both created `jobs_sat.py`. On main, `jobs_sat.py` is the machine lead's solver; the driver this table refers to is `jobs_sat_twokey.py`.
