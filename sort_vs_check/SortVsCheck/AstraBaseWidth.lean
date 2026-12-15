module

public import SortVsCheck.Cell33

@[expose] public section

namespace SortVsCheck

/-- Lift a sorter-family bound at a fixed base width using the proved two-per-key step. -/
theorem sortFamBound_lift_baseWidth {n b B t : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b)
    (hB : SortFamBound n b B) :
    SortFamBound n (b + t) (B + 2 * n * t) := by
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    sortFamBound_add (widthStep_layer hn) hb hB t

/-- A base-width margin certifies separation for the offsets allowed by the
linear checker comparison. -/
theorem strictSeparation_of_baseWidth_margin {n b B t : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b)
    (hB : SortFamBound n b B)
    (hm : (n - 1) * (4 * b - 3) + (n - 2) + (2 * n - 4) * t < B) :
    StrictSeparation n (b + t) := by
  refine strictSeparation_of_sortFamBound hn (by omega) (sortFamBound_lift_baseWidth hn hb hB) ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, b = v + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  rw [show 4 * (v + 1) - 3 = 4 * v + 1 by omega,
      show 2 * (m + 2) - 4 = 2 * m by omega] at hm
  rw [show 4 * (v + 1 + t) - 3 = 4 * (v + t) + 1 by omega]
  calc
    _ = ((m + 2 - 1) * (4 * v + 1) + m + 2 * m * t) + 2 * (m + 2) * t := by
      rw [show m + 2 - 1 = m + 1 by omega]
      ring
    _ < _ := by omega

end SortVsCheck
