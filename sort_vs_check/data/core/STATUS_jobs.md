# STATUS: job cost table (three keys, B2)

1. Table for J1..J7 (equality, compare, check, order type, PLACE, min/median/max, sort) with lower/upper at w = 32 is in `data/core/JOBS.md`; only J1 is closed (63 = 2w-1, new in Lean); J2 63/125, J3 95/251, J4 93/375, J5 -/382, J6 64/340 (median 596), J7 223/660.
2. No-overlap target: `SORT >= J4 + J5 - sigma(w)` (`JobNoOverlapOpen`); full additivity is false because `a_j xor b_j` serves comparators and swaps; the best circuits' arithmetic gives sigma >= 3w+1 (J4 12w-9, J5 12w-2, SORT 21w-12).
3. Measured sharing (cone cut at the order-type wires): 50-gate w=3 sorter has order part 28, move part 33, shared 11 (= 3w+2); the 27-gate w=2 optimum shares 3 of 27; the 72-gate w=4 circuits share 28 (index held late), so sharing is not a fixed 3w+c.
4. Proved here (Lean, no sorry/axiom): `eq_size_ge`, `eq_upper`, `eq_exact` (J1 exact 2w-1); `order_size_ge_essential` (any k-wire order-type code: 3w <= size + k, so 3w-3 for 3 wires); `order3_to_cmp` (E3 order type contains a comparator, same size); `min_size_ge` ((n-1)w); `jobNoOverlap_trivial`; plus aliases for J2, J3, J5, J7.
5. Open (named Props): `OrderCodeLowerOpen L` (beyond 3w-3), `Place3LowerOpen L` (beyond 3(w-1), proved later in `Place3Lower.lean`, see (2)), `MedianLowerOpen L` (2w by input support, not formalised), `JobNoOverlapOpen L4 L5 sigma`; SAT: ORDER3(w=2) in [9,15], min3/med3(w=2) >= 8 (timeouts at s=8 are unknown, not bounds).

## (1) Sharing cap needed

- Lean (`JobCosts.lean`, no sorry/axiom): `JobNoOverlapParam L4 L5 σ` (every B2 3-key sorter: `L4+L5 ≤ size+σ`), `jobNoOverlapOpen_of_param`, `jobNoOverlapParam_of_open`, `strictSeparation_of_sharing` (param + `8w-4+σ ≤ L4+L5` ⇒ `StrictSeparation 3 w`, via `job3_upper` `8w-5`), `separation_of_sharing_cap` (L4=12w-9, L5=12w-2: any `σ w < 16w-6` separates), `sharing_ge_of_sorter`, `sharing_ge_three_w_add_one` (sorter ≤ 21w-12 forces `σ ≥ 3w+1`).
- Margin: separation needs only `σ < 16w-6`, while measured sharing is `3w..7w` (3w+1 forced by constructions, 3w+2 at w=3, 28 at w=4), so a large slack of roughly `9w` remains for the open L4/L5 bounds.

## (2) J5 lower bound (`SortVsCheck/Place3Lower.lean`, no sorry/axiom beyond propext/choice/quot)
1. Proved for every w: `place3_lower_closed`: PLACE(3,w) >= 3(w-1) (c = 3, d = -3), size of the swapped-pair restriction of `Place2.lean` with key 2 = all ones; general n: `placeN_lower_pairs`: PLACE(n,w) >= 3*floor(n/2)*(w-1-ceil(log2 floor(n/2))) for 2 <= n <= 2^b (per-position constant k(n) = 3*floor(n/2), disjoint swapped pairs, `mswap_family_bound`); `placePow_lower` adds the MUX bound (2^b-1)(w-b) for n = 2^b (pairs win: 1.5n > n-1).
2. Why not more by this method: a literal restriction keeping the promise realises only one transposition for n = 3 (each rank is a pair of bits never 11, so a constant or a 2-valued function of one variable; distinct ranks force a single shared variable), so 3 classes per bit position is the ceiling of restriction + class counting; the full S3 routing slice (data: >= 8, upper 12) needs gate elimination relative to the promise domain, and "replace-and-replay" (`reuse_bound`) does not apply directly since off-promise values of gates are unconstrained.
3. Open, named: `Place3SliceOpen 8` (= `Place3LowerOpen (fun w => 8*(w-2))` by `Iff.rfl`, data value of the marginal routing slice with free controls); conditional `place3_lower_of_slice`: PLACE(3,w) >= max(3(w-1), 8(w-2)).
4. Comparison with `Place3LowerOpen` target: needed for strict separation PLACE(3,w) > 8w-5 (place3.md); proved 3w-3 is 5w-2 short, conditional 8w-16 is still 11 short at all w (slope ties the checker); the upper bound 12w-2 leaves slope gap 3 vs 12.
5. Build: `cd sort_vs_check && lake build SortVsCheck.Place3Lower` (about 10 s over the existing build).

## (3) Regimes (helper line)

1. `data/core/REGIMES.md`: explicit B2 upper bounds (checker 4nw-2n-4w+1, plain bucket ~10.9 n 2^w, KK/ALS n w^2 symbolic, Batcher S(p)(7w-4), AKS symbolic) and a crossover table n = 2^4..2^20.
2. Plain bucket vs Batcher crosses at w* = 4, 7, 10 for n = 2^4, 2^10, 2^20, i.e. about 2 log2 log2 n + O(1), NOT log2 n (this corrects the sign in `long_key_regime.md`); the log2 n boundary is only the n w^2 vs n w log n shape. Tags cost log2 n per key per pass, too expensive for w < log2 n.
3. Proved (Lean, `SortVsCheck/Regimes.lean`, formula arithmetic only): Batcher closed form, checker <= network for n = 2^p, three crossover facts, unified Prop implies the two regime Props.
4. Open, named: `CountingOptimalOpen`, `NetworkOptimalOpen` (= `LongKeySortBound 1 c n0` at beta = 1), `SortUnifiedOpen`; regime B optimality is not based on the (reportedly disproved) network coding conjecture. OAI gain (n = 2^w, k = 2w) is a distinctness description-length argument, not rank computation, and is w^eta only.
5. n = 3: nothing beyond constants.
