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

end SortVsCheck
