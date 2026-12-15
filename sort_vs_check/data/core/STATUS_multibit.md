# Multi-bit width steps (status)

1. Needed, exactly: a k-bit step must give g >= 8k (or 8k+e paired with e one-bit 7-steps); any
   constant loss per step is fatal because the base margin is only 1 (at (w,B) = (3,20)).
2. Proved (`SortVsCheck/MultiStep.lean`): the arithmetic (`KStepFrom`, chain/floor composition,
   `strictSeparation_three_of_kStep`, `..._plus_one`, `chain_loss_bound`, `kStep_block`).
3. k = 2 does not escape the loss: the A,C double-two-bit residual at w = 1 has exact minimum
   9 = SORT(3,1) + 3, not 6 + 4; so four fixings at the proved 3 kills give 12 + 9 = 21 = 6 + 15.
4. Verdict: no provable k-bit step with g >= 8k. Missing lemma `TwoStepOpen` (= `WidthStep2 3 16`),
   decomposed as `TwoLevelLossOpen` (4 fixings lose >= 13) + `TwoLevelResidualOpen` (+3).
5. Obstacles: O1/O2 (crux), O3 (per-fixing kills cap at 3); line added in OBSTACLES.md.

## (a) k-bit steps

### What is needed (Lean: `SortVsCheck/MultiStep.lean`)
Checker for three keys: 8w - 5. Separation at width W needs B(W) > 8W - 5. Base margins:
(1,6): 3, (2,12): 1, (3,20): 1. A chain of steps (k_i, g_i) from base (w, B) separates at
W = w + sum k_i iff 8W < B + sum g_i + 5, i.e. net deficit sum(8 k_i - g_i) < B + 5 - 8w
(`strictSeparation_three_of_chain`, `chain_sep_iff_deficit`).
- Constant loss c >= 1 per step: need 8w + c*m < B + 5 for m steps (`chain_loss_bound`); a chain of
  length >= B + 5 never separates (`chain_too_long`). Growing k does not help: it only lowers m.
- g >= 8k from w0: every width >= w0 separates, given bases above the checker at the k widths
  w0..w0+k-1 (`strictSeparation_three_of_kStep`); here w0 = 2, k = 2, g = 16, bases 12, 20
  (`strictSeparation_three_of_twoStepOpen'`).
- g >= 8k + 1: all large widths, any base (`strictSeparation_three_of_kStep_plus_one`, threshold
  w0 + k*8*(w0+k)).
- 8k + e together with e proved one-bit 7-steps is a clean 8-per-bit block (`kStep_block`).
- Proved one-bit 7 gives KStep 3 k (7k) (`kStep_seven`), deficit k. A k-step must beat it by k.
- `KStep n 1/2/3 c` are `WidthStep`, `WidthStep2`, `WidthStep3` (repo's existing names).

### k = 2 on the double-zero residual (SAT, `data/chain27/resid_sat.py`, exact gate minimum)
Restriction: zero the top two bits of keys A and C (4 fixings), residual on the third key and low bits.
| width | fixed | inputs | min residual N | SORT(3,w-2) | extra |
|---|---|---|---|---|---|
| 2 (one level, Four8) | A1=C1=0 | 4 | 8 (G<=7 UNSAT, 8 SAT) | 6 | +2 |
| 3 (two levels) | A1=A2=C1=C2=0 | 5 | 9 (G<=8 UNSAT incl. G=3..5, 9 SAT, 18 s) | 6 | +3 |
| 3 | A1=A2=C1=0 (3 fixings) | 6 | >= 10 (G<=9 UNSAT; G=10 not finished in 120 s) | 6 | >= +4 |
So the one-bit mux extra 2 does not double: two levels at once give +3. With the proved 3 kills
per fixing: 4*3 + 9 = 21 = B(3,1) + 15 < 22, which is B(3,1) + 16. The needed lemma is a fifth-through
-thirteenth kill: the four fixings must lose >= 13 (average 3.25), beyond the proved >= 3 each, or a
different two-bit restriction. The mask question: a mask hiding the top bit must still be read at
level 2, but the data say this does not buy the missing class in the residual; if anything the
second-level kills are smaller (WIDTHS.md: "2 first-reader kills" for A2=C2=0 after A1=C1=0).

### Known circuits (`data/core/multibit_loss.py`, `data/machine/circuits/sort_3_w.json`)
Loss = N(circuit) - N(circuit restricted, top k bits of all three keys = c), maximised over c.
| w | N | k=1 | k=2 | k=3 | 8k |
|---|---|---|---|---|---|
| 2 | 27 | 18 | 27 | | 8, 16 |
| 3 | 51 | 21 | 39 | 51 | 8, 16, 24 |
| 4 | 72 | 21 | 42 | 60 | 8, 16, 24 |
Far above 8k because these circuits (27, 51, 72 gates against proved lower bounds 14, 20) are
loose; the restriction of a loose circuit says nothing about the minimum. Not evidence either way.

### Verdict
No k-bit step with g >= 8k is provable here. Exact missing lemma for k = 2: `TwoStepOpen`
(= `WidthStep2 3 16`), via `TwoLevelLossOpen` (loss >= 13 on four fixings) and
`TwoLevelResidualOpen` (residual >= B + 3; true at w = 1 by SAT). `twoStepOpen_of_loss_residual`
proves they imply it. Blocking: O1/O2 (a gate that merges the third key's top with lower-bit
sorting) and O3 (per-fixing kills cap at 3).
