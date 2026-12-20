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

/-- Three keys: sorting is strictly harder than checking at every key width. -/
theorem strictSeparation_three_all {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_twoKey_six twoKey_six hW

end SortVsCheck
