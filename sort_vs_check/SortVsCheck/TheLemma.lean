module

public import SortVsCheck.PairTie

/-!
# The one lemma

`one_lemma` (`TwoKeyPairSixFrom1`, defined in `PairTie.lean`) is the single assumed statement:
for two keys of width `m ≥ 3`, some bit pair `j` (chosen per family) can be tied, to `0` or to
`1`, so that at least six classes disappear. Tying any pair leaves the sorter of the other bits.
Proved so far: four, at the top pair (`step4`).

Derived from it with no other assumption:
* `piece_seed14`: two keys of three bits need at least 14 classes (from the proved 8 at width 2).
* `twoKey_six_minus_four`: two keys of `m ≥ 2` bits need at least `6m − 4` classes.
* `strictSeparation_three_all`: three keys, sorting is strictly harder than checking at every width.

The top-pair version `TwoKeyTopSixFrom1` implies `one_lemma` (`twoKeyPairSix_of_topSix`) and is
only ever used as an explicit hypothesis, as is the stronger `6m − 2`.
-/

@[expose] public section
namespace SortVsCheck

/-- **OPEN (the one lemma).** -/
theorem one_lemma : TwoKeyPairSixFrom1 := by
  sorry

/-- Two keys of `m ≥ 2` bits need `≥ 6m − 4` classes. -/
theorem twoKey_six_minus_four (m : ℕ) (hm : 2 ≤ m) : SortFamBound 2 m (6 * m - 4) := by
  have := sortFamBound_two_of_seed_pair (w₀ := 1) (fun w hw => one_lemma w hw)
    (sortFamBound_two_4w (by omega : 2 ≤ 1 + 1)) (m - 2)
  rw [show 1 + 1 + (m - 2) = m by omega] at this
  exact sortFamBound_mono this (by omega)

theorem piece_seed14 : SortFamBound 2 3 14 := twoKey_six_minus_four 3 (by omega)

/-- Three keys: sorting is strictly harder than checking at every key width. -/
theorem strictSeparation_three_all {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_pairSix one_lemma hW

end SortVsCheck
