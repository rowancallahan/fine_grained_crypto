module

public import SortVsCheck.ManyKey
public import SortVsCheck.OneBitBetter
public import SortVsCheck.SmallCases

/-!
# Margins: proved gaps between sorting and checking

Each theorem exhibits a checker and a number `m ≥ 1` such that every sorter has at least
`m` more gates than that checker. Basis: all 2-input gates (`B2`), size = gate count.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- One-bit keys, `n ≥ 3`: every sorter has at least `n` more gates than some checker. -/
theorem margin_one_bit {n : ℕ} (hn : 3 ≤ n) :
    ∃ K : Circuit (fullSignature 2 Bool) (n * 1) 1, ChecksSorted B2 K ∧
      ∀ S : Circuit (fullSignature 2 Bool) (n * 1) (n * 1), Sorts B2 S → K.size + n ≤ S.size := by
  obtain ⟨K, hK, hs⟩ := exists_checker_B2 (n := n) (w := 1) (by omega) le_rfl
  refine ⟨K, hK, fun S hS => ?_⟩
  have := one_bit_sorting_lower_bound_better hn S hS
  omega

/-- Two keys of `w ≥ 1` bits: every sorter has at least one more gate than some checker. -/
theorem margin_two_key {w : ℕ} (hw : 1 ≤ w) :
    ∃ K : Circuit (fullSignature 2 Bool) (2 * w) 1, ChecksSorted B2 K ∧
      ∀ S : Circuit (fullSignature 2 Bool) (2 * w) (2 * w), Sorts B2 S → K.size + 1 ≤ S.size := by
  obtain ⟨K, hK, hs⟩ := exists_checker_B2 (n := 2) (w := w) le_rfl hw
  refine ⟨K, hK, fun S hS => ?_⟩
  have := many_key_lower_bound 2 w le_rfl hw S hS
  omega

/-- Three 2-bit keys: every sorter has at least one more gate than the 10-gate checker. -/
theorem margin_three_two (S : Circuit (fullSignature 2 Bool) (3 * 2) (3 * 2)) (hS : Sorts B2 S) :
    SmallCases.check32.size + 1 ≤ S.size := by
  have := many_key_lower_bound 3 2 (by omega) (by omega) S hS
  rw [SmallCases.check32_size]; omega

/-- **Target (open): separation for every `n ≥ 2` and `w ≥ 1`.** Some checker is strictly smaller
than every sorter. Proved below for `w = 1` (all `n`), `n = 2` (all `w`) and `(n, w) = (3, 2)`. -/
def StrictSeparation (n w : ℕ) : Prop :=
  ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K ∧
    ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S → K.size < S.size

theorem strictSeparation_two_key {w : ℕ} (hw : 1 ≤ w) : StrictSeparation 2 w := by
  obtain ⟨K, hK, h⟩ := margin_two_key hw
  exact ⟨K, hK, fun S hS => by have := h S hS; omega⟩

theorem strictSeparation_one_bit {n : ℕ} (hn : 2 ≤ n) : StrictSeparation n 1 := by
  rcases Nat.lt_or_ge n 3 with h2 | h3
  · obtain rfl : n = 2 := by omega
    exact strictSeparation_two_key le_rfl
  · obtain ⟨K, hK, h⟩ := margin_one_bit h3
    exact ⟨K, hK, fun S hS => by have := h S hS; omega⟩

theorem strictSeparation_three_two : StrictSeparation 3 2 :=
  ⟨SmallCases.check32, SmallCases.check32_correct, fun S hS => by
    have := margin_three_two S hS; omega⟩

/-- Open: the separation for all `n ≥ 2`, `w ≥ 1`. -/
theorem strictSeparation_all (n w : ℕ) (hn : 2 ≤ n) (hw : 1 ≤ w) : StrictSeparation n w := by
  sorry

end SortVsCheck
