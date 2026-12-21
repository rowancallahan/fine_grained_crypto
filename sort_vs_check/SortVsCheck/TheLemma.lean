module

public import SortVsCheck.PairTie

/-!
# The one lemma

`one_lemma` is the single assumed statement: two keys of `m ≥ 3` bits need at least `6m − 4`
classes (`m = 2` is proved: `sortFamBound_two_4w` gives 8).

**Changed statement (2026-12-21).** Until this date `one_lemma` was `TwoKeyPairSixFrom1`
(PairTie.lean): for every two-key sorter family of width `≥ 3`, some bit pair can be tied so that
at least six classes disappear. That statement is refuted at table level by
`CircTest.astraFive_tables` (AstraFive.lean): a 224-gate width-3 sorter losing exactly five
classes under every one of the six ties (transfer from tables to `N` by hand). The old statement
was only ever used to derive the bound below, which is weaker (`twoKeySixMinusFour_of_pairSix`,
TheLemmaWeak.lean) and cannot be refuted by a large circuit. Equivalent form: `NoMinCex`
(MinCex.lean, `noMinCex_of_twoKeySixMinusFour`).

Derived from it with no other assumption:
* `piece_seed14`: two keys of three bits need at least 14 classes.
* `twoKey_six_minus_four`: two keys of `m ≥ 2` bits need at least `6m − 4` classes.
* `strictSeparation_three_all`: three keys, sorting is strictly harder than checking at every width.
-/

@[expose] public section
namespace SortVsCheck

/-- **OPEN (the one lemma).** Two keys of `m ≥ 3` bits need `≥ 6m − 4` classes. -/
theorem one_lemma (m : ℕ) (hm : 3 ≤ m) : SortFamBound 2 m (6 * m - 4) := by
  sorry

/-- Two keys of `m ≥ 2` bits need `≥ 6m − 4` classes. -/
theorem twoKey_six_minus_four (m : ℕ) (hm : 2 ≤ m) : SortFamBound 2 m (6 * m - 4) := by
  rcases Nat.lt_or_ge m 3 with h | h
  · obtain rfl : m = 2 := by omega
    exact sortFamBound_mono (sortFamBound_two_4w (by omega : 2 ≤ 2)) (by omega)
  · exact one_lemma m h

theorem piece_seed14 : SortFamBound 2 3 14 := twoKey_six_minus_four 3 (by omega)

/-- Three keys: sorting is strictly harder than checking at every key width. -/
theorem strictSeparation_three_all {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W := by
  rcases Nat.lt_or_ge W 5 with h | h
  · exact strictSeparation_three_le_four hW (by omega)
  · exact strictSeparation_three_of_sixMinusFour
      (fun m hm => twoKey_six_minus_four m (by omega)) (by omega : 4 ≤ W)

end SortVsCheck
