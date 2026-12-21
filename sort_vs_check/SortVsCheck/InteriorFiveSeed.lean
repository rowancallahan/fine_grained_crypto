module

public import SortVsCheck.InteriorFiveDual
public import SortVsCheck.TwoKeySeed14
public import SortVsCheck.Tiny.Sort22c

/-!
# Consequences of the non-top five-loss statement

`NonTopFive` (the statement of `nonTop_five`, proved in `InteriorFiveMain` when available) gives
* `pairFiveAt3_of_nonTopFive`: `PairFiveAt3` (via the dual bridge, pair `j = 1`);
* `twoKey_five_m_of_nonTopFive`: `∀ m ≥ 2, SortFamBound 2 m (5 * m - 2)` (induction on the bottom
  tie from `sort22_N8`).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- At every non-top pair of a two-key sorter family of width `w + 2`, one of the two ties loses
at least five classes. -/
def NonTopFive : Prop :=
  ∀ (w : ℕ) (S : Finset (BF (2 * (w + 2)))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) → ∀ j : Fin (w + 2), j ≠ 0 →
      N (S.image (precomp (embIns (w + 1) false j))) + 5 ≤ N S ∨
        N (S.image (precomp (embIns (w + 1) true j))) + 5 ≤ N S

theorem pairFiveAt3_of_nonTopFive (H : NonTopFive) : PairFiveAt3 := by
  intro S hS hW _
  refine ⟨1, ?_⟩
  rw [N_dual_embAt]
  exact H 1 S hS hW 1 (by decide)

theorem twoKeyN_five_step (H : NonTopFive) {w B : ℕ} (h : TwoKeyN (w + 1) B) :
    TwoKeyN (w + 2) (B + 5) := by
  intro S hS hW
  have hj : (Fin.last (w + 1)) ≠ 0 := by simp [Fin.ext_iff]
  rcases H w S hS hW _ hj with h0 | h1
  · obtain ⟨s0, w0⟩ := tie0_fam (Fin.last (w + 1)) hS hW
    have := h _ s0 w0
    have e : embAt w (Fin.last (w + 1)) = embIns (w + 1) false (Fin.last (w + 1)) := rfl
    rw [e] at this
    omega
  · obtain ⟨s1, w1⟩ := tie1_fam (Fin.last (w + 1)) hS hW
    have := h _ s1 w1
    rw [N_dual_embAt] at this
    omega

theorem twoKey_five_m_of_nonTopFive (H : NonTopFive) :
    ∀ m, 2 ≤ m → SortFamBound 2 m (5 * m - 2) := by
  have key : ∀ k, TwoKeyN (k + 2) (5 * (k + 2) - 2) := by
    intro k
    induction k with
    | zero => exact sort22_N8
    | succ k ih =>
      have := twoKeyN_five_step H (w := k + 1) ih
      rwa [show 5 * (k + 2) - 2 + 5 = 5 * (k + 1 + 2) - 2 by omega] at this
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  exact twoKeyN_iff.mpr (key k)

end SortVsCheck

#print axioms SortVsCheck.pairFiveAt3_of_nonTopFive
#print axioms SortVsCheck.twoKey_five_m_of_nonTopFive
