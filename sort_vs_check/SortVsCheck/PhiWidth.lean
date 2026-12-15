module

public import SortVsCheck.PhiK2Small
public import SortVsCheck.PhiSepBase

/-!
# Width-thresholded two-sided Φ key lemma

`PhiLemmaK2 3` is FALSE (`not_phiLemmaK2_three`, counterexample at `w = 1`).  The chain only ever
uses the lemma at the width at hand, so we restate it from a width threshold `w0` on.
`PhiLemmaK2W K w0` is OPEN; every theorem using it is CONDITIONAL.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- **OPEN.** Two-sided Φ key lemma for all `n ≥ 2` and all widths `w ≥ w0`. -/
def PhiLemmaK2W (K w0 : ℕ) : Prop := ∀ n w : ℕ, 2 ≤ n → w0 ≤ w → PhiLemmaK2At K n w

theorem phiLemmaK2W_of_K {K : ℕ} (h : PhiLemmaK2 K) : PhiLemmaK2W K 1 := fun n w hn hw => h n w hn hw

/-- CONDITIONAL on the lemma at the single width `w`. -/
theorem phiBound_stepAt {K n w B : ℕ} (hK : PhiLemmaK2At K n w) (hn : 2 ≤ n)
    (hB : PhiBound n w B) : PhiBound (n + 1) w (B + (5 * w - K)) := by
  intro S F hF hS hW
  obtain ⟨σ, c, hσ⟩ := hK S F hF hS hW
  cases c
  · have := phi_step_core hn hB hF hS hW σ
    simp only [rlSide, Bool.false_eq_true, ite_false] at hσ
    omega
  · have := phi_step_core hn hB hF.dualSort (sl_dual hS) (wires_dualSort hW) σ
    rw [phi_dualSort] at this
    simp only [rlSide, ite_true] at hσ
    omega

theorem phiBound_of_twoAt {K w B2 : ℕ} (hK : ∀ n, 2 ≤ n → PhiLemmaK2At K n w)
    (h : PhiBound 2 w B2) : ∀ k : ℕ, PhiBound (2 + k) w (B2 + k * (5 * w - K))
  | 0 => by simpa using h
  | k + 1 => by
    have := phiBound_stepAt (hK (2 + k) (by omega)) (by omega) (phiBound_of_twoAt hK h k)
    rwa [show B2 + k * (5 * w - K) + (5 * w - K) = B2 + (k + 1) * (5 * w - K) by ring] at this

/-- CONDITIONAL (open: `PhiLemmaK2W K w0`). -/
theorem sortFamBound_of_phiW {K w0 : ℕ} (hK : PhiLemmaK2W K w0) {n w : ℕ} (hn : 2 ≤ n)
    (hw : w0 ≤ w) : SortFamBound n w (2 * w + (n - 2) * (5 * w - K)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  have h := phiBound_of_twoAt (fun m hm => hK m w hm hw) (phiBound_two_outputs w) k
  intro S F hF hS hW
  rw [Nat.add_sub_cancel_left]
  exact (h S F hF hS hW).trans (phi_le_N S _)

/-- CONDITIONAL (open: `PhiLemmaK2W 3 w0`). Separation for `n ≥ 4`, `w ≥ max 2 w0`. -/
theorem strictSeparation_of_phiW {w0 n w : ℕ} (hK : PhiLemmaK2W 3 w0) (hn : 4 ≤ n)
    (hw : 2 ≤ w) (hw0 : w0 ≤ w) : StrictSeparation n w := by
  refine strictSeparation_of_sortFamBound (by omega) (by omega)
    (sortFamBound_of_phiW hK (by omega) hw0) ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 + k := ⟨n - 4, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = 2 + v := ⟨w - 2, by omega⟩
  rw [show 4 + k - 1 = 3 + k by omega, show 4 + k - 2 = 2 + k by omega,
    show 4 * (2 + v) - 3 = 5 + 4 * v by omega, show 5 * (2 + v) - 3 = 7 + 5 * v by omega]
  nlinarith

/-- CONDITIONAL (open: `PhiLemmaK2W 3 w0`). `9 · checker ≤ 8 · sorter`, `n ≥ 8`, `w ≥ max 3 w0`. -/
theorem sorter_ratio_of_phiW {w0 n w : ℕ} (hK : PhiLemmaK2W 3 w0) (hn : 8 ≤ n) (hw : 3 ≤ w)
    (hw0 : w0 ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧
      ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
        9 * C.size ≤ 8 * S.size := by
  obtain ⟨C, hC, hs⟩ := exists_checker_B2 (n := n) (w := w) (by omega) (by omega)
  refine ⟨C, hC, fun S hS => ?_⟩
  have := size_of_sortFamBound (sortFamBound_of_phiW hK (n := n) (by omega) hw0) S hS
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 + k := ⟨n - 8, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = 3 + v := ⟨w - 3, by omega⟩
  rw [show 8 + k - 1 = 7 + k by omega, show 8 + k - 2 = 6 + k by omega,
    show 4 * (3 + v) - 3 = 9 + 4 * v by omega] at hs
  rw [show 8 + k - 2 = 6 + k by omega, show 5 * (3 + v) - 3 = 12 + 5 * v by omega] at this
  nlinarith

end SortVsCheck
