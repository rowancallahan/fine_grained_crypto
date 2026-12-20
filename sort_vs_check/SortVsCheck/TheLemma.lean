module

public import SortVsCheck.O2At

/-!
# The one lemma

`twoKey_six` is the single assumed statement (OPEN, `sorry`, listed in the report):
every circuit family that sorts two keys of `m ≥ 4` bits has at least `6m − 2` gate classes.

Everything below it is proved from it with no other hypothesis.
Proved so far towards it: `4m` (`sortFamBound_two_4w`). Best known circuits: about `7m`.
-/

@[expose] public section
namespace SortVsCheck

/-- **OPEN (the one lemma).** Sorting two keys of `m ≥ 4` bits needs `≥ 6m − 2` classes. -/
theorem twoKey_six (m : ℕ) (hm : 4 ≤ m) : SortFamBound 2 m (6 * m - 2) := by
  sorry

/-- Three keys: sorting is strictly harder than checking at every key width (from `twoKey_six`). -/
theorem strictSeparation_three_all {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_twoKey_six twoKey_six hW

end SortVsCheck
