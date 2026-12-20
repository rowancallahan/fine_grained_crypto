# Threshold form of O2 (three keys, long widths)

Lean: `SortVsCheck/O2Threshold.lean`. Built, standard axioms only, no sorry / axiom / native_decide.
The open Prop appears only as a hypothesis.
Build lines: `lake build SortVsCheck.O2Threshold` → `Build completed successfully (5492 jobs).`; full `lake build` → `Build completed successfully (5825 jobs).`
`#print axioms` of the three main theorems: `[propext, Classical.choice, Quot.sound]`.

## 1. Statements

- `TightO2From w₀ := ∀ w ≥ w₀, TightO2 w`. In `TightO2 w` the keys have width w+2 and the low width is m = w+1, so this means O2 for all m ≥ w₀+1.
- `sortFamBound_three_seven_mul : 2 ≤ A → SortFamBound 3 A (7A)`. This is the proved seed: 14 at A = 2 (Four8), then +7 per bit.
- `sortFamBound_of_tightO2From_seed`: from any seed B at width w₀+1, `TightO2From w₀` gives `SortFamBound 3 (w₀+1+k) (B+8k)`.
  The proof uses `muxResidualLower_two_of_tightO2` → `widthStep_of_muxResidual` with `peel_eight_of_L8 l8Theta` on the small-loss branch.
- `sortFamBound_of_tightO2From : TightO2From w₀ → W ≥ w₀+1 → SortFamBound 3 W (8W − (w₀+1))`.
  So the explicit constant is **c = w₀+1**.
- `strictSeparation_three_of_tightO2From_three : TightO2From 3 → ∀ W ≥ 1, StrictSeparation 3 W`.
  - W ≤ 4: from the proved 7W bound (7W > 8W − 5 iff W ≤ 4), via `strictSeparation_three_le_four`.
  - W ≥ 4: from 8W − 4 > 8W − 5.
- `strictSeparation_three_of_tightO2From_seed` and `..._gain`: for a larger threshold, any seed with
  B(3, w₀+1) > 8(w₀+1) − 5 works; equivalently an extra g ≥ w₀ − 3 classes on top of 7(w₀+1).

## Arithmetic: can slope 8 beat 8W − 5?

- Slope 8 equals the checker's slope. It **preserves** the margin at the threshold width A = w₀+1 and never creates one.
- The margin at A is 7A − (8A − 5) = 5 − A.
- Threshold m ≥ 4 (w₀ = 3, A = 4): margin 28 − 27 = +1. **Enough: separation at every width.**
  This is exactly Astra's threshold. It is tight in two ways:
  - It needs the +1 of B(3,2) = 14 (Four8). The older seed 7A − 1 gives 27 = 8·4 − 5, a tie, not strict.
  - It needs O2 from m = 4 on. From m = 5 on (A = 5) gives 35 = 8·5 − 5, a tie.
- Threshold m ≥ m₀ = A in general: the extra one-time gain needed is **A − 4 classes at width A beyond 7A**.
  Equivalently the same number of +9 steps below the threshold, or one bigger base fact.
  Where it could come from:
  - (i) `MuxResidualLower 1 2` (the Five13 cell). It gives B(3,3) = 22, i.e. +1 at width 3, which survives the +7 steps. That covers A = 5 (m ≥ 5).
  - (ii) An extra +1 per step in the 7-step range (O2 at small m, here open).
  - (iii) A `+9` step (`sortFamBound_nine_from_mux` needs MuxResidualLower w 3 plus L9Small).
  - (iv) SAT-certified base values above 7A at A = 5, 6. Out of reach today: SORT(3,2) itself is only known in [14, 25].

## 2. TightO2 at m ≥ 4: what Astra's lemmas discharge

`TightO2 w` must refute: B ≤ every family bound at width m; N(T) = B+1 for the double-zero residual T; zero slice exactly B;
`Mask.Masked` at the last top; one-slice count `one` in [4m, B − m]; and B ≥ 6m − 2.

**The B that the iteration actually needs.** `MuxResidualLower` quantifies over every B, but the chain above only feeds it
B = 8m − 4 (threshold 3). B ≤ 6m − 1 is already closed unconditionally (`twoTopZeroW_six_add_one`, 6m+1 classes). So the live range is
6m ≤ B ≤ 8m − 4. The winner one-slice count n then lies in [4m, B+1−2m], which is up to [4m, 6m − 3].

| Hypothesis / sub-case of TightO2 (m ≥ 4) | Status | Lemma |
|---|---|---|
| zero slice exactly B, compact family exactly B | proved | `muxResidual_tight` (AstraTight) |
| last top masked (two-loss branch excluded) | proved | `muxResidual_tight`, `muxResidual_lastTop` |
| one-slice count in [4m, B − m] | proved | `muxResidual_tight_winner_interval` |
| B ≥ 6m − 2; B ≤ 6m − 1 closed outright | proved | `twoTopZeroW_six_add_one` |
| a winner pattern with 4m ≤ n ≤ B+1−2m | proved | `muxResidual_tight_pattern` |
| B = 6m: masked branch → exact two-key chain `TwoKeyExactChain`, or the WinnerReader exception | proved (reduction only) | `muxResidual_tight_masked_chain`, `twoKey_exact_tree` |
| exact two-key node: ≥ 3m top-dependent classes after one zero | proved, no size hyp | `twoKey_dependent_three` |
| exact node, one-class loss: mask parent has a cheap independent prefix (≤ N − 3m) | proved | `twoKey_parent_small` |
| exact node: some mask parent depends on ≤ m+2 low coordinates | proved (needs N ≤ 4(w+3)) | `twoKey_exact_small_parent` |
| exact node, m ≥ 4: opposite masks have distinct parents | proved (needs N ≤ 4m+1) | `twoKey_no_shared_wide` |
| strict majority of weak inversions with two ignored inputs | proved (counting) | `inversion_majority` |
| **B = 6m: exclude an exact two-key chain node** (combine small parent, inversion majority and distinct parents into a contradiction) | **OPEN** | — |
| **B = 6m: exclude the WinnerReader exception** (signed reader of top and a winning low bit, no literal parity) | **OPEN** | — |
| **6m < B ≤ 8m − 4** (the range the iteration needs): one slice n ∈ [4m, 6m−3] is NOT an exact two-key family. None of the exactness lemmas apply: their hypotheses `N ≤ 4m+1`, one-class loss and `cap` fail. | **OPEN, untouched** | — |

## Verdict

- The threshold form is proved as a conditional:
  - `TightO2From 3 → SortFamBound 3 W (8W−4)` for W ≥ 4;
  - `TightO2From 3 → StrictSeparation 3 W` for all W.
- Astra's m ≥ 4 is exactly the largest threshold that needs no extra gain, given B(3,2) = 14.
- What remains is not just the B = 6m case Astra works on. Astra's two-key lemmas only touch B = 6m, and there they reduce to two open exclusions.
- The iteration uses B = 8m − 4. There the residual's one slice may carry up to 2m − 3 classes above an exact two-key sorter, and nothing proved covers that.
- A cheaper sufficient statement is `TightO2` at the single value B = 8m − 4 per width. I did not restate it in Lean: it would need a per-B version of `muxResidualLower_two_of_tightO2`. That is straightforward but adds nothing until that range has an attack.
