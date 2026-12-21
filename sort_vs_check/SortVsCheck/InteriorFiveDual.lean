module

public import SortVsCheck.PairTie

/-!
# Dual bridge for the tie at value `1`

Tying a pair to `0` on the dual family loses as many classes as tying it to `1` on the family:
`N ((S.image dual).image (precomp (embIns m false j))) = N (S.image (precomp (embIns m true j)))`.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

theorem negIn_embIns (m : ℕ) (c : Bool) (j : Fin (m + 1)) (z : Fin (2 * m) → Bool) :
    negIn (embIns m c j z) = embIns m (!c) j (negIn z) := by
  funext p
  obtain ⟨i, k, rfl⟩ := pos_surjective p
  cases k using Fin.succAboveCases j with
  | x => simp [negIn]
  | p k => simp [negIn]

theorem dual_precomp_embIns (m : ℕ) (c : Bool) (j : Fin (m + 1)) (f : BF (2 * (m + 1))) :
    dual (precomp (embIns m c j) f) = precomp (embIns m (!c) j) (dual f) := by
  funext z
  simp only [dual, precomp, negIn_embIns, Bool.not_not]

/-- **Dual bridge.** -/
theorem N_dual_embIns (m : ℕ) (j : Fin (m + 1)) (S : Finset (BF (2 * (m + 1)))) :
    N ((S.image dual).image (precomp (embIns m false j))) =
      N (S.image (precomp (embIns m true j))) := by
  rw [← N_dual (S.image (precomp (embIns m true j))), Finset.image_image, Finset.image_image]
  congr 2
  funext f
  exact (dual_precomp_embIns m true j f).symm

theorem N_dual_embAt (w : ℕ) (j : Fin (w + 2)) (S : Finset (BF (2 * (w + 2)))) :
    N ((S.image dual).image (precomp (embAt w j))) =
      N (S.image (precomp (embIns (w + 1) true j))) := by
  have : embAt w j = embIns (w + 1) false j := rfl
  rw [this]; exact N_dual_embIns (w + 1) j S

end SortVsCheck

#print axioms SortVsCheck.N_dual_embIns
#print axioms SortVsCheck.N_dual_embAt
