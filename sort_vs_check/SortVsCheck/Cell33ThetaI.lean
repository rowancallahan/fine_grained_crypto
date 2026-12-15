module

public import SortVsCheck.Cell33ThetaH

/-!
# Cell `(3,3)` THETA, part I: the pure two-top member `q` of THETA1
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ} (T : Tc m)

theorem fd_le {s : Fin m} {f : ℕ} (hf : FirstDep T.toCx s f) {j : ℕ}
    (hj : ¬IndepOf s (T.g j)) : f ≤ j := by
  by_contra h
  push Not at h
  exact hj (hf.2.2 j h)

theorem isX_idx {j : ℕ} (hj : j < T.n) (hX : IsXf T.Tt (T.g j)) :
    j = T.iA ∨ j = T.iM ∨ j = T.iO := by
  rcases hX with h | h | h
  · left; exact T.inj j hj _ T.hiA.1 (h.trans T.hiA.2.symm)
  · right; left; exact T.inj j hj _ T.hiM.1 (h.trans T.hiM.2.symm)
  · right; right; exact T.inj j hj _ T.hiO.1 (h.trans T.hiO.2.symm)

theorem q_core {Φ : Bool → Bool → Bool} (hΦt : Φ true true = true) (hΦf : Φ false false = false)
    {s1 s2 : Fin m} {W : BF m} {h : Bool → Bool → Bool} (β : Bool)
    (hψ : ∀ z, h β (W z) = Φ (z s1) (z s2)) : ∃ σ, ∀ z, W z = xor σ (Φ (z s1) (z s2)) := by
  have e1 := hψ (fun _ => true)
  have e2 := hψ (fun _ => false)
  simp only [hΦt] at e1
  simp only [hΦf] at e2
  have hx : ∀ x, h β x = xor x (h β false) := by
    intro x
    cases hw1 : W (fun _ => true) <;> cases hw2 : W (fun _ => false) <;> rw [hw1] at e1 <;>
      rw [hw2] at e2 <;> cases x <;> simp_all
  refine ⟨h β false, fun z => ?_⟩
  have := hψ z
  rw [hx] at this
  revert this
  generalize W z = w
  generalize Φ (z s1) (z s2) = p
  generalize h β false = σ
  cases w <;> cases p <;> cases σ <;> simp

theorem exists_q (hH : HSmall T) {t0 s1 s2 : Fin m} (hTt : T.Tt = {t0, s1, s2}) (h01 : t0 ≠ s1)
    (h02 : t0 ≠ s2) (h12 : s1 ≠ s2) {f1 : ℕ} (hf1 : FirstDep T.toCx t0 f1)
    (hf1X : f1 = T.iA ∨ f1 = T.iO) :
    ∃ q Φ, q < f1 ∧ (Φ = (fun a b : Bool => a && b) ∨ Φ = (fun a b : Bool => a || b)) ∧
      ∀ z, T.g q z = Φ (z s1) (z s2) := by
  obtain ⟨b0, hcase⟩ := first_form T.toCx hf1
  obtain ⟨h, W, hWmem, hWI, hg⟩ : ∃ (h : Bool → Bool → Bool) (W : BF m),
      (W = T.U f1 ∨ W = T.V f1) ∧ IndepOf t0 W ∧ T.g f1 = fun z => h (z t0) (W z) := by
    rcases hcase with ⟨hU, hV⟩ | ⟨hV, hU⟩
    · refine ⟨fun x y => T.op f1 (xor b0 x) y, T.V f1, Or.inr rfl, hV, ?_⟩
      rw [T.gate f1 hf1.1, hU]; rfl
    · refine ⟨fun x y => T.op f1 y (xor b0 x), T.U f1, Or.inl rfl, hU, ?_⟩
      rw [T.gate f1 hf1.1, hV]; rfl
  have hn := hf1.1
  have u1 : ∀ z (c : Bool), upd t0 c z s1 = z s1 := fun z c => upd_ne h01.symm c z
  have u2 : ∀ z (c : Bool), upd t0 c z s2 = z s2 := fun z c => upd_ne h02.symm c z
  -- the cofactor
  obtain ⟨Φ, hΦ, hΦt, hΦf, β, hψ⟩ : ∃ Φ : Bool → Bool → Bool,
      (Φ = (fun a b : Bool => a && b) ∨ Φ = (fun a b : Bool => a || b)) ∧
      Φ true true = true ∧ Φ false false = false ∧ ∃ β : Bool,
        ∀ z, h β (W z) = Φ (z s1) (z s2) := by
    rcases hf1X with rfl | rfl
    · refine ⟨fun a b => a && b, Or.inl rfl, rfl, rfl, true, fun z => ?_⟩
      have e := congrFun hg (upd t0 true z)
      rw [T.hiA.2, hTt, thrOn_three h01 h02 h12] at e
      simp only [upd_same, u1, u2, hWI z true] at e
      rw [← e]
      cases z s1 <;> cases z s2 <;> simp
    · refine ⟨fun a b => a || b, Or.inr rfl, rfl, rfl, false, fun z => ?_⟩
      have e := congrFun hg (upd t0 false z)
      rw [T.hiO.2, hTt, thrOn_three h01 h02 h12] at e
      simp only [upd_same, u1, u2, hWI z false] at e
      rw [← e]
      cases z s1 <;> cases z s2 <;> simp
  obtain ⟨σ, hσ⟩ := q_core hΦt hΦf β hψ
  -- W is not trivial
  have hWT : ¬Triv W := by
    intro hT
    rcases hΦ with rfl | rfl
    · refine triv_dep_unique hT h12 (i := s1) (j := s2) (z := fun _ => true) (z' := fun _ => true)
        (c := false) (c' := false) ?_ ?_ <;> simp [hσ, upd_ne h12, upd_ne h12.symm] <;>
        cases σ <;> simp
    · refine triv_dep_unique hT h12 (i := s1) (j := s2) (z := fun _ => false) (z' := fun _ => false)
        (c := true) (c' := true) ?_ ?_ <;> simp [hσ, upd_ne h12, upd_ne h12.symm] <;>
        cases σ <;> simp
  have hwire : Triv W ∨ ∃ j < f1, W = T.g j := by
    rcases hWmem with rfl | rfl
    · exact T.wU f1 hn
    · exact T.wV f1 hn
  obtain ⟨q, hq, hWq⟩ := hwire.resolve_left hWT
  have hqn : q < T.n := lt_trans hq hn
  have hz := T.z0 q hqn
  have hσf : σ = false := by
    have := hσ (fun _ => false)
    rw [← hWq] at hz
    rw [hz] at this
    rw [hΦf] at this
    revert this; cases σ <;> simp
  refine ⟨q, Φ, hq, hΦ, fun z => ?_⟩
  rw [← hWq, hσ z, hσf]
  simp

end

end Theta
end SortVsCheck
