module

public import SortVsCheck.PhiDual
public import SortVsCheck.PhiBase

/-!
# Separation conditional on the two-sided Φ key lemma ONLY

Uses the PROVED base `phiBound_two_outputs : PhiBound 2 w (2w)` in place of the open `PhiBase2`.
CONDITIONAL on the single OPEN Prop `PhiLemmaK2 3`.
-/

@[expose] public section

namespace SortVsCheck

/-- CONDITIONAL (open: `PhiLemmaK2 K`). Family bound from the proved two-key base `2w`. -/
theorem sortFamBound_of_phi2_base {K : ℕ} (hK : PhiLemmaK2 K) {n w : ℕ} (hn : 2 ≤ n)
    (hw : 1 ≤ w) : SortFamBound n w (2 * w + (n - 2) * (5 * w - K)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  have h := phiBound_of_two2 hK hw (phiBound_two_outputs w) k
  intro S F hF hS hW
  rw [Nat.add_sub_cancel_left]
  exact (h S F hF hS hW).trans (phi_le_N S _)

/-- CONDITIONAL (open: `PhiLemmaK2 3` only). Strict separation for all `n ≥ 4`, `w ≥ 2`. -/
theorem strictSeparation_of_phi2_only {n w : ℕ} (hK : PhiLemmaK2 3) (hn : 4 ≤ n)
    (hw : 2 ≤ w) : StrictSeparation n w := by
  refine strictSeparation_of_sortFamBound (by omega) (by omega)
    (sortFamBound_of_phi2_base hK (by omega) (by omega)) ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 + k := ⟨n - 4, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = 2 + v := ⟨w - 2, by omega⟩
  rw [show 4 + k - 1 = 3 + k by omega, show 4 + k - 2 = 2 + k by omega,
    show 4 * (2 + v) - 3 = 5 + 4 * v by omega, show 5 * (2 + v) - 3 = 7 + 5 * v by omega]
  nlinarith

end SortVsCheck
