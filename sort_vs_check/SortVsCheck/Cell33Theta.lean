module

public import SortVsCheck.Cell33ThetaK

/-!
# The cell `(3, 3)`: `Cell33Theta` is a theorem

`cell33Theta : Cell33Theta` and the unconditional `strictSeparation_three_three`.

The proof follows `data/cell33/PROOF.md` (sections 0-5), formalised on a normalised derivation of
the classes of the family (files `Cell33ThetaA` ... `Cell33ThetaK`):

* `Theta.theta_core`: for a derivation containing the three top outputs, with no single top fixed
  to a constant making three classes non-new, setting all tops to some constant `c` makes seven
  indices non-new (cases `theta0`, `theta1`);
* `Theta.theta_kill`: therefore `N (S ∘ Z_c) + 7 ≤ N S`;
* `cell33Theta`: for `c = 1` pass to the dual family.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ}

theorem thr_not_triv {Tt : Finset (Fin m)} (hT : Tt.card = 3) {f : BF m} (hf : IsXf Tt f) :
    ¬Triv f := by
  intro hTr
  obtain ⟨s, hs⟩ : Tt.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨s', s'', h1, h2, h3, hTt⟩ := triple hT hs
  have hs' : s' ∈ Tt := by rw [hTt]; simp
  have dep : ∀ {t : Fin m}, t ∈ Tt → ∃ z c, f (upd t c z) ≠ f z := by
    intro t ht
    obtain ⟨z, hz⟩ := flipX hT ht hf
    by_cases h : f (upd t false z) = f z
    · exact ⟨z, true, fun h' => hz (h.trans h'.symm)⟩
    · exact ⟨z, false, h⟩
  obtain ⟨z1, c1, d1⟩ := dep hs
  obtain ⟨z2, c2, d2⟩ := dep hs'
  exact triv_dep_unique hTr h1 d1 d2

theorem thrOn_false {Tt : Finset (Fin m)} {k : ℕ} (hk : 1 ≤ k) :
    thrOn Tt k (fun _ => false) = false := by
  simp [thrOn]
  omega

theorem negIn_Zc (Tt : Finset (Fin m)) (c : Bool) (z : Fin m → Bool) :
    Zc Tt c (negIn z) = negIn (Zc Tt (!c) z) := by
  funext p
  by_cases h : p ∈ Tt <;> simp [Zc, negIn, h]

theorem dual_precomp_Zc (Tt : Finset (Fin m)) (c : Bool) (f : BF m) :
    dual (precomp (Zc Tt c) f) = precomp (Zc Tt (!c)) (dual f) := by
  funext z
  simp only [dual, precomp, negIn_Zc Tt c]

theorem N_Zc_dual (S : Finset (BF m)) (Tt : Finset (Fin m)) (c : Bool) :
    N ((S.image dual).image (precomp (Zc Tt (!c)))) = N (S.image (precomp (Zc Tt c))) := by
  rw [← N_dual (S.image (precomp (Zc Tt c))), Finset.image_image, Finset.image_image]
  congr 2
  funext f
  exact (dual_precomp_Zc Tt c f).symm

end

theorem theta_core {m : ℕ} (T : Tc m) (hH : HSmall T) :
    ∃ c, ∃ I : Finset ℕ, I.card = 7 ∧ ∀ i ∈ I, i < T.n ∧ NonNew T.g (Zc T.Tt c) i := by
  by_cases h : ∃ s ∈ T.Tt, AO T s
  · obtain ⟨s, hs, hao⟩ := h
    exact theta1 T hH hs hao
  · push Not at h
    exact theta0 T hH h

theorem theta_kill {w : ℕ} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    (hsmall : ∀ (i : Fin 3) (c : Bool), ¬ (N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S)) :
    ∃ c : Bool, N (S.image (precomp (Zc (TtS w) c))) + 7 ≤ N S := by
  obtain ⟨n, g, op, U, V, D⟩ := exists_der hS
  have hcard := TtS_card (w := w)
  have idx : ∀ (k : ℕ) (p : Fin (3 * (w + 2))), 1 ≤ k → IsXf (TtS w) (thrOn (TtS w) k) →
      (∀ z, F z p = thrOn (TtS w) k z) → ∃ i, i < n ∧ g i = thrOn (TtS w) k := by
    intro k p hk hX hFp
    have hfun : (fun z => F z p) = thrOn (TtS w) k := funext hFp
    have hw := hW p
    rw [hfun] at hw
    have hmem : thrOn (TtS w) k ∈ S := hw.resolve_left fun ha => thr_not_triv hcard hX (atom_triv ha)
    obtain ⟨i, hi, e⟩ := D.cover _ hmem (thr_not_triv hcard hX)
    refine ⟨i, hi, ?_⟩
    rw [← e]
    exact norm_eq_self (thrOn_false hk)
  obtain ⟨iA, hiA, hgA⟩ := idx 3 (pos 0 0) (by omega) (Or.inl rfl) (topA hF)
  obtain ⟨iM, hiM, hgM⟩ := idx 2 (pos 1 0) (by omega) (Or.inr (Or.inl rfl)) (topM hF)
  obtain ⟨iO, hiO, hgO⟩ := idx 1 (pos 2 0) (by omega) (Or.inr (Or.inr rfl)) (topO hF)
  let T : Tc (3 * (w + 2)) :=
    { n := n, g := g, op := op, U := U, V := V, gate := D.gate, wU := D.wU, wV := D.wV,
      nt := D.nt, z0 := D.z0, inj := D.inj, Tt := TtS w, hT := hcard, iA := iA, iM := iM,
      iO := iO, hiA := ⟨hiA, hgA⟩, hiM := ⟨hiM, hgM⟩, hiO := ⟨hiO, hgO⟩ }
  have hH : HSmall T := by
    intro s hs c I hI
    by_contra hlt
    push Not at hlt
    obtain ⟨i, rfl⟩ := mem_TtS.1 hs
    have := kill_of_nonnew D (upd (pos i 0) c) (upd_atom _ c) I hI
    exact hsmall i c (by omega)
  obtain ⟨c, I, hI7, hI⟩ := theta_core T hH
  refine ⟨c, ?_⟩
  have := kill_of_nonnew D (Zc (TtS w) c) (Zc_atom _ c) I hI
  omega

theorem zero_eq_Zc (w : ℕ) :
    (zero (∅ : Finset (Fin 3)) : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool) =
      Zc (TtS w) false := by
  funext z p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  simp only [zero_pos, Zc]
  have : (pos i j : Fin (3 * (w + 2))) ∈ TtS w ↔ j = 0 := by
    rw [mem_TtS]
    constructor
    · rintro ⟨i', h⟩
      exact (pos_eq_iff.1 h).2.symm
    · rintro rfl
      exact ⟨i, rfl⟩
  by_cases hj : j = 0
  · subst hj
    have h0 : (pos i 0 : Fin (3 * (w + 2))) ∈ TtS w := mem_TtS.2 ⟨i, rfl⟩
    simp [h0]
  · have h1 : ¬(pos i j : Fin (3 * (w + 2))) ∈ TtS w := fun h => hj (this.1 h)
    simp [hj, h1]

end Theta

/-- **The THETA case of `data/cell33/PROOF.md`.** -/
theorem cell33Theta : Cell33Theta := by
  intro w F S hF hS hW hsmall
  obtain ⟨c, hc⟩ := Theta.theta_kill hF hS hW hsmall
  cases c
  · refine peel_of_zero hF hS hW ?_
    rw [Theta.zero_eq_Zc]
    exact hc
  · refine peel_dual (peel_of_zero hF.dualSort (sl_dual hS) ?_ ?_)
    · intro p
      obtain ⟨i', j, rfl⟩ := pos_surjective p
      rw [dualSort_wire]
      exact isWire_dual (hW _)
    · rw [Theta.zero_eq_Zc]
      have e := Theta.N_Zc_dual S (Theta.TtS w) true
      have e2 := N_dual S
      simp only [Bool.not_true] at e
      omega

/-- **`StrictSeparation 3 3`**, unconditionally. -/
theorem strictSeparation_three_three : StrictSeparation 3 3 :=
  strictSeparation_three_three_of_theta cell33Theta

/-- **Proved:** for three keys, one more bit layer costs at least `7` classes (any width ≥ 1 base). -/
theorem widthStep_three_seven : WidthStep 3 7 :=
  widthStep_three_seven_of_theta cell33Theta

/-- **Proved:** three 3-bit keys need at least `20` classes (checker: `19`). -/
theorem sortFamBound_three_three : SortFamBound 3 3 20 :=
  sortFamBound_three_three_of_theta cell33Theta

end SortVsCheck
