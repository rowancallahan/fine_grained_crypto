module

public import SortVsCheck.FromTheLemma

/-!
# Three-key separation from the top-six step alone (no seed)

Three keys need only `6m − 4` for two keys (`strictSeparation_three_of_sixMinusFour`:
one key step adds `2w`, and `8w − 4 > 8w − 5`). So:

* seed `SortFamBound 2 3 14` (instead of 16) plus `TwoKeyTopSix` suffices;
* `TwoKeyTopSixFrom1` (the same step, also allowed at width `3`, i.e. `w = 1`) suffices alone,
  starting from the proved `SortFamBound 2 2 8` (`sortFamBound_two_4w`).

All results here take their open premises as hypotheses.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- **REFUTED (table level):** `CircTest.astraFive_tables` (AstraFive.lean) is a 224-gate width-3 sorter losing exactly five classes under all six ties; the transfer from tables to `N` is by hand. Kept for reference; do not use. (It implies `TwoKeyPairSixFrom1`.)

The top-six step for every two-key width `w + 2 ≥ 3`. Same as `TwoKeyTopSix`, with `1 ≤ w`. -/
def TwoKeyTopSixFrom1 : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    N (S.image (precomp (emb0 (w + 1)))) + 6 ≤ N S ∨
      N ((S.image dual).image (precomp (emb0 (w + 1)))) + 6 ≤ N S

theorem twoKeyTopSix_of_from1 (H : TwoKeyTopSixFrom1) : TwoKeyTopSix :=
  fun w hw => H w (by omega)

/-- One step, under a step hypothesis valid at `w`. -/
theorem twoKeyN_six_step_at {w B : ℕ}
    (H : ∀ S : Finset (BF (2 * (w + 2))), SL S →
      (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
      N (S.image (precomp (emb0 (w + 1)))) + 6 ≤ N S ∨
        N ((S.image dual).image (precomp (emb0 (w + 1)))) + 6 ≤ N S)
    (h : TwoKeyN (w + 1) B) : TwoKeyN (w + 2) (B + 6) := by
  intro S hS hW
  rcases H S hS hW with h0 | h1
  · have := h _ (sl_cmp _ (emb0_atom (w + 1)) hS) (sort2_emb0_wires hW)
    omega
  · have := h _ (sl_cmp _ (emb0_atom (w + 1)) (sl_dual hS))
      (sort2_emb0_wires (sort2_dual_wires hW))
    omega

/-- From a seed `B` at width `w₀ + 1` and the step at every `w ≥ w₀`: width `w₀ + 1 + k` has
`B + 6k`. -/
theorem sortFamBound_two_of_seed {w₀ B : ℕ}
    (H : ∀ w, w₀ ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
      (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
      N (S.image (precomp (emb0 (w + 1)))) + 6 ≤ N S ∨
        N ((S.image dual).image (precomp (emb0 (w + 1)))) + 6 ≤ N S)
    (hs : SortFamBound 2 (w₀ + 1) B) :
    ∀ k, SortFamBound 2 (w₀ + 1 + k) (B + 6 * k)
  | 0 => by simpa using hs
  | k + 1 => by
    have ih := twoKeyN_iff.mp (sortFamBound_two_of_seed H hs k)
    have := twoKeyN_six_step_at (w := w₀ + k) (H (w₀ + k) (by omega))
      (by rwa [show w₀ + k + 1 = w₀ + 1 + k by omega])
    rw [show w₀ + k + 2 = w₀ + 1 + (k + 1) by omega,
      show B + 6 * k + 6 = B + 6 * (k + 1) by omega] at this
    exact twoKeyN_iff.mpr this

/-- **Seed 14 suffices.** `TwoKeyTopSix` plus `SortFamBound 2 3 14` separate three keys at
every width. -/
theorem strictSeparation_three_of_seed14 (H : TwoKeyTopSix) (h14 : SortFamBound 2 3 14)
    {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W := by
  rcases Nat.lt_or_ge W 5 with h | h
  · exact strictSeparation_three_le_four hW (by omega)
  · refine strictSeparation_three_of_sixMinusFour (fun m hm => ?_) (by omega : 4 ≤ W)
    have := sortFamBound_two_of_seed (w₀ := 2) (fun w hw => H w hw) h14 (m - 3)
    rw [show 2 + 1 + (m - 3) = m by omega] at this
    exact sortFamBound_mono this (by omega)

/-- **No seed.** `TwoKeyTopSixFrom1` alone separates three keys at every width, from the proved
`SortFamBound 2 2 8`. -/
theorem strictSeparation_three_of_from1 (H : TwoKeyTopSixFrom1) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W := by
  rcases Nat.lt_or_ge W 5 with h | h
  · exact strictSeparation_three_le_four hW (by omega)
  · refine strictSeparation_three_of_sixMinusFour (fun m hm => ?_) (by omega : 4 ≤ W)
    have := sortFamBound_two_of_seed (w₀ := 1) (fun w hw => H w hw)
      (sortFamBound_two_4w (by omega : 2 ≤ 1 + 1)) (m - 2)
    rw [show 1 + 1 + (m - 2) = m by omega] at this
    exact sortFamBound_mono this (by omega)

/-- `TwoKeyTopSixFrom1` also gives the seed 14 that `strictSeparation_three_of_seed14` needs. -/
theorem seed14_of_from1 (H : TwoKeyTopSixFrom1) : SortFamBound 2 3 14 := by
  have := sortFamBound_two_of_seed (w₀ := 1) (fun w hw => H w hw)
    (sortFamBound_two_4w (by omega : 2 ≤ 1 + 1)) 1
  simpa using this

end SortVsCheck

#print axioms SortVsCheck.strictSeparation_three_of_seed14
#print axioms SortVsCheck.strictSeparation_three_of_from1
#print axioms SortVsCheck.seed14_of_from1
