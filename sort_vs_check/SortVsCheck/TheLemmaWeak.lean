module

public import SortVsCheck.MinCex

/-!
# Prepared weaker form of the one lemma (no `sorry`)

Candidate replacement for `one_lemma`: the bound itself, `TwoKeySixMinusFour`
(sorting two keys of `m ≥ 2` bits needs `≥ 6m − 4` classes), or equivalently `NoMinCex`.
Unlike the pair statements, neither can be refuted by large circuits: a counterexample must be
*small* (`N ≤ 6m − 5`). Everything here is an implication; no new assumption is added.
-/

@[expose] public section
namespace SortVsCheck

/-- The `6m − 4` bound for two keys, `m ≥ 2`. -/
def TwoKeySixMinusFour : Prop := ∀ m, 2 ≤ m → SortFamBound 2 m (6 * m - 4)

theorem twoKeySixMinusFour_of_noMinCex (H : NoMinCex) : TwoKeySixMinusFour := fun m hm => by
  have := sixMinusFour_of_noMinCex H (m - 2)
  rwa [show m - 2 + 2 = m by omega] at this

theorem noMinCex_of_twoKeySixMinusFour (H : TwoKeySixMinusFour) : NoMinCex := by
  intro w _ _ S ⟨hS, hW, hN⟩
  have := twoKeyN_iff.mp (H (w + 2) (by omega)) S hS hW
  omega

/-- The current one lemma implies the weak form. -/
theorem twoKeySixMinusFour_of_pairSix (H : TwoKeyPairSixFrom1) : TwoKeySixMinusFour := by
  intro m hm
  have := sortFamBound_two_of_seed_pair (w₀ := 1) (fun w hw => H w hw)
    (sortFamBound_two_4w (by omega : 2 ≤ 1 + 1)) (m - 2)
  rw [show 1 + 1 + (m - 2) = m by omega] at this
  exact sortFamBound_mono this (by omega)

/-- Three keys from the weak form. -/
theorem strictSeparation_three_of_twoKeySixMinusFour (H : TwoKeySixMinusFour) {W : ℕ}
    (hW : 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_noMinCex (noMinCex_of_twoKeySixMinusFour H) hW

end SortVsCheck

#print axioms SortVsCheck.strictSeparation_three_of_twoKeySixMinusFour
#print axioms SortVsCheck.twoKeySixMinusFour_of_pairSix
