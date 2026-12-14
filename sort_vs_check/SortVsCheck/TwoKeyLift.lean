module

public import SortVsCheck.Tiny.Sort22

/-!
# Lifting base cases for two keys

`step4` (peel the top bit pair, four classes die) turns any class-count lower bound for
sorting two `w₀`-bit keys into one for all `w ≥ w₀` with slope 4.

Main results: `TwoKeyN`, `twoKeyN_succ`, `twoKeyN_lift`, `two_key_N_of_base`,
`two_key_lower_bound_of_base`, and the instance `two_key_lower_bound_4w1`
(`4 * w - 1` gates for `w ≥ 2`, from `sort22_N`).
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-- Every straight-line family containing the outputs of the two-key sorter on `w` bits has at
least `B` non-trivial classes. -/
def TwoKeyN (w B : ℕ) : Prop :=
  ∀ S : Finset (BF (2 * w)), SL S → (∀ p, IsWire S (fun z => sort2 w z p)) → B ≤ N S

/-- One more bit pair costs four classes. -/
theorem twoKeyN_succ {w B : ℕ} (h : TwoKeyN (w + 1) B) : TwoKeyN (w + 2) (B + 4) := by
  intro S hS hW
  have h4 := step4 hS hW
  have ih := h (S.image (precomp (emb0 (w + 1)))) (sl_cmp _ (emb0_atom (w + 1)) hS) (by
    intro p
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    have e : (fun z => sort2 (w + 1) z (pos i j)) =
        precomp (emb0 (w + 1)) (fun z => sort2 (w + 2) z (pos i j.succ)) := by
      funext z; exact (sort2_emb0 (w + 1) z i j).symm
    rw [e]
    exact isWire_cmp _ (emb0_atom (w + 1)) (hW _))
  omega

theorem twoKeyN_lift {w₀ B : ℕ} (h0 : 1 ≤ w₀) (h : TwoKeyN w₀ B) :
    ∀ k, TwoKeyN (w₀ + k) (B + 4 * k)
  | 0 => by simpa using h
  | k + 1 => by
    have ih := twoKeyN_lift h0 h k
    obtain ⟨v, hv⟩ : ∃ v, w₀ + k = v + 1 := ⟨w₀ + k - 1, by omega⟩
    rw [hv] at ih
    have := twoKeyN_succ ih
    rw [show w₀ + (k + 1) = v + 2 by omega, show B + 4 * (k + 1) = B + 4 * k + 4 by omega]
    exact this

theorem two_key_N_of_base {w₀ B : ℕ} (h0 : 1 ≤ w₀) (h : TwoKeyN w₀ B) {w : ℕ} (hw : w₀ ≤ w) :
    TwoKeyN w (B + 4 * (w - w₀)) := by
  have := twoKeyN_lift h0 h (w - w₀)
  rwa [show w₀ + (w - w₀) = w by omega] at this

/-- A class-count base case at `w₀` bits gives a gate lower bound for all `w ≥ w₀`. -/
theorem two_key_lower_bound_of_base {w₀ B : ℕ} (h0 : 1 ≤ w₀) (h : TwoKeyN w₀ B) {w : ℕ}
    (hw : w₀ ≤ w) (C : Circuit (fullSignature 2 Bool) (2 * w) (2 * w)) (hC : Sorts B2 C) :
    B + 4 * (w - w₀) ≤ C.size := by
  have hb := two_key_N_of_base h0 h hw (gateSet C.program B2)
    (sl_gateSet C.program B2 (fanInAtMost_two_full C.program)) (by
      intro p
      have e : (fun z => sort2 w z p) = C.program.wireFunction B2 (C.outputs p) := by
        funext z
        rw [← hC.eval_eq_sort2 z]
        rfl
      rw [e]
      exact isWire_wireFunction _ _ _)
  have hc : (gateSet C.program B2).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction B2 j))
  exact hb.trans ((N_le_card _).trans hc)

/-- **Sorting two `w`-bit keys needs `4 * w - 1` gates** in `B₂`, for `w ≥ 2`. -/
theorem two_key_lower_bound_4w1 {w : ℕ} (hw : 2 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (2 * w) (2 * w)) (hC : Sorts B2 C) :
    4 * w - 1 ≤ C.size := by
  have := two_key_lower_bound_of_base (w₀ := 2) (B := 7) (by omega) sort22_N hw C hC
  omega

end SortVsCheck
