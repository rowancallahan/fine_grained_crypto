module

public import SortVsCheck.TwoKeyTopSix

/-!
# The one lemma, and its two pieces

`twoKey_six`: every circuit family that sorts two keys of `m ≥ 4` bits has at least `6m − 2`
gate classes. Three-key separation at every width follows from it alone.

It is now derived from two smaller OPEN statements (both `sorry`, both listed in the report):

* `piece_step` (`TwoKeyTopSix`): for two keys of width `≥ 4`, tying the top bit pair to `0` or
  to `1` removes at least six classes. Proved so far: four (`step4_split`).
* `piece_seed` (`TwoKeySeed16`): sorting two keys of three bits needs at least 16 classes.
  Proved so far: 12 (`4m`). Best known circuit: 17.

`piece_step` is stronger than `twoKey_six` needs; if it turns out false, `twoKey_six` goes back
to being the single assumed lemma.
-/

@[expose] public section
namespace SortVsCheck

/-- **OPEN (piece 1, the step).** -/
theorem piece_step : TwoKeyTopSix := by
  sorry

/-- **OPEN (piece 2, the seed).** -/
theorem piece_seed : TwoKeySeed16 := by
  sorry

/-- The one lemma: sorting two keys of `m ≥ 4` bits needs `≥ 6m − 2` classes. -/
theorem twoKey_six (m : ℕ) (hm : 4 ≤ m) : SortFamBound 2 m (6 * m - 2) :=
  sortFamBound_two_six piece_step piece_seed m (by omega)

/-- **OPEN (piece 2', the weaker seed).** Sorting two keys of three bits needs `≥ 14` classes.
This is all the three-key separation needs; `piece_seed` (16) is only for the stronger `twoKey_six`. -/
theorem piece_seed14 : SortFamBound 2 3 14 := by
  sorry

/-- From `piece_step` and `piece_seed14`: sorting two keys of `m ≥ 3` bits needs `≥ 6m − 4`. -/
theorem twoKey_six_minus_four : ∀ m, 3 ≤ m → SortFamBound 2 m (6 * m - 4) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = 3 + k := ⟨m - 3, by omega⟩
  induction k with
  | zero => exact piece_seed14
  | succ k ih =>
    have hk := twoKeyN_iff.mp (ih (by omega))
    have := twoKeyN_six_step piece_step (w := 1 + k + 1) (by omega)
      (by rwa [show 1 + k + 1 + 1 = 3 + k by omega])
    rw [show 1 + k + 1 + 2 = 3 + (k + 1) by omega,
      show 6 * (3 + k) - 4 + 6 = 6 * (3 + (k + 1)) - 4 by omega] at this
    exact twoKeyN_iff.mpr this

/-- Three keys: sorting is strictly harder than checking at every key width.
Rests on `piece_step` and `piece_seed14` only. -/
theorem strictSeparation_three_all {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W := by
  rcases Nat.lt_or_ge W 5 with h | h
  · exact strictSeparation_three_le_four hW (by omega)
  · exact strictSeparation_of_sortFamBound (by omega) (by omega)
      (sortFamBound_succ (n := 2) (by omega) W _ (twoKey_six_minus_four W (by omega))) (by omega)

end SortVsCheck
