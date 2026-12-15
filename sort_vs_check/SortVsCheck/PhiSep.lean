module

public import SortVsCheck.Phi
public import SortVsCheck.KeyZeroSep

/-!
# Conditional separation from the Φ measure

CONDITIONAL on the two OPEN Props `PhiLemmaK K` and `PhiBase2` (see `Phi.lean`).
If every family loses Φ-rank `≥ 4w − K` at some key, with `K ≤ w + 2`, then every
sorter is strictly larger than some checker, for all `n ≥ 2`, `w ≥ 1`.
-/

@[expose] public section

namespace SortVsCheck

/-- CONDITIONAL (open: `PhiLemmaK K`, `PhiBase2`). -/
theorem strictSeparation_of_phi {K : ℕ} (hK : PhiLemmaK K) (hB : PhiBase2) {n w : ℕ}
    (hn : 2 ≤ n) (hw : 1 ≤ w) (hKw : K ≤ w + 2) : StrictSeparation n w := by
  refine strictSeparation_of_sortFamBound hn hw (sortFamBound_of_phi hK hB hn hw) ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  have h1 : 4 * w - 2 ≤ 5 * w - K := by omega
  have h2 : (2 + k - 1) * (4 * w - 3) + (2 + k - 2) = (4 * w - 3) + k * (4 * w - 2) := by
    rw [show 2 + k - 1 = 1 + k by omega, show 2 + k - 2 = k by omega, Nat.add_mul, one_mul,
      show 4 * w - 2 = (4 * w - 3) + 1 by omega, Nat.mul_add, mul_one]; ring
  rw [h2, show 2 + k - 2 = k by omega]
  have := Nat.mul_le_mul_left k h1
  omega

/-- CONDITIONAL instance `K = 3` (the smallest `K` consistent with the data): all `n ≥ 2`, `w ≥ 1`. -/
theorem strictSeparation_of_phi_three (hK : PhiLemmaK 3) (hB : PhiBase2) {n w : ℕ}
    (hn : 2 ≤ n) (hw : 1 ≤ w) : StrictSeparation n w :=
  strictSeparation_of_phi hK hB hn hw (by omega)

end SortVsCheck
