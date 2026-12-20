module

public import SortVsCheck.SeedFree

/-!
# The one lemma

`one_lemma` (`TwoKeyTopSixFrom1`, defined in `SeedFree.lean`) is the single assumed statement:
for two keys of width `m ≥ 3`, tying the top bit pair to `0` or to `1` removes at least six
classes. Proved so far: four (`step4`).

Derived from it with no other assumption:
* `piece_step`: the same for widths `m ≥ 4` (`TwoKeyTopSix`).
* `piece_seed14`: two keys of three bits need at least 14 classes (from the proved 8 at width 2).
* `twoKey_six_minus_four`: two keys of `m ≥ 2` bits need at least `6m − 4` classes.
* `strictSeparation_three_all`: three keys, sorting is strictly harder than checking at every width.

The stronger `6m − 2` (`sortFamBound_two_six`) needs the seed `TwoKeySeed16` and is only ever
used as an explicit hypothesis.
-/

@[expose] public section
namespace SortVsCheck

/-- **OPEN (the one lemma).** -/
theorem one_lemma : TwoKeyTopSixFrom1 := by
  sorry

theorem piece_step : TwoKeyTopSix := twoKeyTopSix_of_from1 one_lemma

theorem piece_seed14 : SortFamBound 2 3 14 := seed14_of_from1 one_lemma

/-- Two keys of `m ≥ 2` bits need `≥ 6m − 4` classes. -/
theorem twoKey_six_minus_four (m : ℕ) (hm : 2 ≤ m) : SortFamBound 2 m (6 * m - 4) := by
  have := sortFamBound_two_of_seed (w₀ := 1) (fun w hw => one_lemma w hw)
    (sortFamBound_two_4w (by omega : 2 ≤ 1 + 1)) (m - 2)
  rw [show 1 + 1 + (m - 2) = m by omega] at this
  exact sortFamBound_mono this (by omega)

/-- Three keys: sorting is strictly harder than checking at every key width. -/
theorem strictSeparation_three_all {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_from1 one_lemma hW

end SortVsCheck
