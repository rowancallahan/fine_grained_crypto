# Per-key step: what the k2-column proofs give (2026-12-15)

"Per key" means the increase of the proved bound when n grows by 1, w fixed.

## Proved in Lean (standard axioms)

| w | sorter bound | per key | checker upper bound | per key | margin |
|---|---|---|---|---|---|
| 1 | 3n − 3 (`one_bit_sorting_lower_bound_better`) | 3 | 2n − 3 (`exists_checker_B2`) | 2 | n (grows) |
| 2 | 5n − 3 (`BlockZero.sorter_bound`, 2nw + n − 3) | 5 | 5n − 5 − n%2 (`CheckerTwo.exists_checker_B2_two`) | 5 | 2 + n%2 (constant) |
| w | 2nw + n − 3 | 2w + 1 | (n−1)(4w−3) + (n−2) | 4w − 2 | negative slope for w ≥ 2 |

So at w = 2 sorter and checker slopes are EQUAL (5 = 5): the margin is constant. Any +1 on the sorter's per-key step at
w = 2 gives a margin linear in n.

## Where each per-key number comes from

- Sorter, 3 per key at w = 1: `OneBitBetter.step3` (used in `sl_bound_better_aux`, `sl_bound_of_base`). Restrict one input
  x := c; three classes die: the first non-trivial gate g, the first non-factoring gate g* (one input becomes constant), and one
  extreme output (AND under 0 / OR under 1). Induction N(n) ≥ N(n−1) + 3.
- Sorter, +2 per key per extra bit layer: `ManyKey.layer` → `BlockZero.layerLoss_two_mul` (LayerLoss n (2n)): zeroing the top
  bit of every key loses ≥ 2n classes; `thr_block_loss` (thresholds on a block lose ≥ 2k − 2). `sl_of_layerLoss` stacks layers:
  c·(w−1) + (3n−3). Per key: 3 + 2(w − 1) = 2w + 1. At w = 2: 5.
- Checker, 5 per key at w = 2 (only w = 2): `CheckerTwo.block_synth`. t_i = l_i ∧ ¬l_{i+1}; k_i ≤ k_{i+1} iff the 1-bit
  sequence (h_i, h_i ⊕ t_i, h_{i+1}) is sorted; t_{i−1} ∧ t_i = 0 lets the middle h_i be dropped: 9 gates per two comparisons
  + 1 AND per block = 10 per two keys.

## Is it generic in w? What breaks at w = 3

- Sorter step 2w + 1: generic in w (LayerLoss holds for every w ≥ 2), but the per-layer loss 2n is TIGHT for the method:
  masking families (data/blockzero/, ATTEMPTS "Block-zeroing conjecture REFUTED") lose exactly 2n when the top layer is zeroed.
  So the layer step cannot exceed 2 per key per layer by this argument.
- Checker trick: does NOT generalise. At w ≥ 3 the borrow T_i = [low_i > low_{i+1}] on (w−1)-bit lows can fire for both
  neighbours (low_{i−1} > low_i > low_{i+1}), so dropping h_i needs a 5-gate gadget (2–4 refuted exhaustively, data/kw/):
  net loss 1. The reduction itself (x_i = h_i ⊕ T_i) is valid for all w but costs exactly the generic (n−1)(4w−3)+(n−2).

## Candidates for a bigger key step (data only, not proved)

- One-bit step "some x := c kills ≥ 4" (would give 4 per key at w = 1, hence 6 per key at w = 2): REFUTED. n = 4: two
  11-class families with all 8 single kills = 3 (exhaustive); n = 5: a 17-gate threshold circuit with all 10 kills = 3.
- Two-key step "some ordered pair of restrictions kills ≥ 8" (= 4 per key): holds for EVERY SL family of ≤ 11 classes containing
  T1..T4 at n = 4 (complete chunked C++ search, results_L11/); L = 12 partial (71/512 chunks, all clean, stopped). Holds on all
  sampled n = 5, 6 circuits (pair substitution min 8 / 9). No proof idea yet: the 3-kill argument applied twice gives 6.
- If the two-key step holds for all n: one-bit sorter ≥ 4n − c, so via `sl_bound_of_base`-style induction plus LayerLoss the
  2-bit sorter ≥ 6n − c' against the 5n − 5 checker: margin ≈ n. This is the cheapest route to a growing 2-bit margin found.
- Exact data: SORT(n,1) = 2, 6, 10 (n = 2, 3, 4; slope 4 so far); SORT(5,1) ∈ [13, 16] (13 by C++ only).
