module

public import SortVsCheck.CheckerTwo

/-!
# What is still open about strict separation

Proved: `w = 1` (all `n ≥ 2`), `w = 2` (all `n ≥ 2`, `CheckerTwo`), `n = 2` (all `w ≥ 1`).
Open: `n ≥ 3` and `w ≥ 3` (`strictSeparation_open`). `strictSeparation_all` is proved from it.
-/

@[expose] public section

namespace SortVsCheck

/-- **Open**: separation for `n ≥ 3` keys of `w ≥ 3` bits. -/
theorem strictSeparation_open (n w : ℕ) (hn : 3 ≤ n) (hw : 3 ≤ w) : StrictSeparation n w := by
  sorry

/-- Separation for all `n ≥ 2`, `w ≥ 1`, from the proved cells and `strictSeparation_open`. -/
theorem strictSeparation_all (n w : ℕ) (hn : 2 ≤ n) (hw : 1 ≤ w) : StrictSeparation n w := by
  rcases Nat.lt_or_ge n 3 with h2 | h3
  · obtain rfl : n = 2 := by omega
    exact strictSeparation_two_key hw
  · rcases Nat.lt_or_ge w 3 with hw3 | hw3
    · obtain rfl | rfl : w = 1 ∨ w = 2 := by omega
      · exact strictSeparation_one_bit hn
      · exact CheckerTwo.strictSeparation_two_bit hn
    · exact strictSeparation_open n w h3 hw3

end SortVsCheck
