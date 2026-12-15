import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Semiring
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Restrictions with entries in a subring

The tensors themselves still have coefficients in the ambient field.
For a valuation ring this relation allows only integral substitutions.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Valued
open Spectral

variable {K S : Type}
variable [Field K]
variable [Fintype S]
variable (O : Subring K)
variable {A B C D : Raw K S}

def Restricts (A B : Raw K S) : Prop :=
  ∃ L : (s : S) → B.leg s → A.leg s → K, (∀ s x y, L s x y ∈ O) ∧
    ∀ x, B.coeff x = ∑ i : A.term, ∏ s, ∑ y : A.leg s, L s (x s) y * A.factor i s y

variable {O}

theorem top_restricts (h : A.Restricts B) : Restricts ⊤ A B := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun _ _ _ => trivial, hL⟩

theorem Restricts.forget (h : Restricts O A B) : A.Restricts B := by
  obtain ⟨L, _, hh⟩ := h
  exact ⟨L, hh⟩

theorem Restricts.pullback (f : ∀ s, B.leg s → A.leg s)
    (h : ∀ x, B.coeff x = A.coeff (fun s => f s (x s))) : Restricts O A B := by
  classical
  refine ⟨fun s x y => if y = f s x then 1 else 0, ?_, fun x => ?_⟩
  · intro s x y
    by_cases h : y = f s x <;> simp [h]
  · rw [h]
    simp [Raw.coeff, ite_mul]

theorem Restricts.refl (A : Raw K S) : Restricts O A A :=
  Restricts.pullback (fun _ x => x) (fun _ => rfl)

theorem Restricts.trans (h : Restricts O A B) (g : Restricts O B C) : Restricts O A C := by
  classical
  obtain ⟨L, hl, h⟩ := h
  obtain ⟨M, hm, g⟩ := g
  refine ⟨fun s x z => ∑ y, M s x y * L s y z,
    fun s x z => O.sum_mem (fun y _ => O.mul_mem (hm s x y) (hl s y z)), fun x => ?_⟩
  rw [g, B.expand]
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun s y => M s (x s) y * ∑ z, L s y z * A.factor i s z)]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

def equiv (O : Subring K) : Setoid (Raw K S) where
  r A B := Restricts O A B ∧ Restricts O B A
  iseqv := ⟨fun A => ⟨.refl A, .refl A⟩, fun h => ⟨h.2, h.1⟩,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

theorem forget_equiv (h : (equiv O).r A B) : A ≈ B := ⟨h.1.forget, h.2.forget⟩

theorem equiv_coeff (f : ∀ s, A.leg s ≃ B.leg s)
    (h : ∀ x, A.coeff x = B.coeff (fun s => f s (x s))) : (equiv O).r A B := by
  refine ⟨Restricts.pullback (fun s => (f s).symm) ?_, Restricts.pullback (fun s => f s) h⟩
  intro x
  simp only [h, Equiv.apply_symm_apply]

theorem relabel (e : A.term ≃ B.term) (f : ∀ s, A.leg s ≃ B.leg s)
    (h : ∀ i s x, A.factor i s x = B.factor (e i) s (f s x)) : (equiv O).r A B := by
  refine equiv_coeff f fun x => ?_
  simp only [Raw.coeff, h]
  exact e.sum_comp (fun i => ∏ s, B.factor i s (f s (x s)))

end OAI.LinearAlgebra.MatrixExponent.Valued
