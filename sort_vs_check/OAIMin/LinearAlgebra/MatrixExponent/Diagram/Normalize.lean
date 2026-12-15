import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Replacement
import Mathlib.Algebra.BigOperators.Ring.Finset

section
/-! # Subdivision preserves the contraction in every characteristic -/

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type}
variable [Field F]
variable {a b : Wire}
variable (G : Diagram F a b)
variable (x : Val a)
variable (y : Val b)

private def inflate (s : G.E → Bool) : G.End → Bool :=
  Sum.elim (Sum.elim (bits a x) s) (Sum.elim (bits b y) s)

private theorem joint_one (s : G.E → Bool) (j : G.Joint) :
    G.normalized.vertex x y (G.inflate x y s) (.inr j) = 1 := by
  rcases j with i | j | e
  · change (if bits a x i = bits a x i then 1 else 0) = 1
    simp
  · change (if bits b y j = bits b y j then 1 else 0) = 1
    simp
  · change (if s e = s e then 1 else 0) = 1
    simp

private theorem product_inflate (s : G.E → Bool) :
    ∏ v, G.normalized.vertex x y (G.inflate x y s) v = ∏ v, G.vertex x y s v := by
  rw [Fintype.prod_sum_type]
  have hj : (∏ j : G.Joint, G.normalized.vertex x y (G.inflate x y s) (.inr j)) = 1 :=
    Finset.prod_eq_one (fun j _ => G.joint_one x y s j)
  rw [hj, mul_one]
  rfl

private theorem exists_inflate (z : G.End → Bool)
    (hz : ∏ v, G.normalized.vertex x y z v ≠ 0) :
    ∃ s, G.inflate x y s = z := by
  classical
  have ne (j : G.Joint) := Finset.prod_ne_zero_iff.mp hz (.inr j) (Finset.mem_univ _)
  refine ⟨fun e => z (.inl (.inr e)), funext ?_⟩
  rintro ((i|e)|(j|e))
  · have h := ne (.inl i)
    change (if bits a x i = z (.inl (.inl i)) then (1 : F) else 0) ≠ 0 at h
    simpa [inflate] using h
  · rfl
  · have h := ne (.inr (.inl j))
    change (if z (.inr (.inl j)) = bits b y j then (1 : F) else 0) ≠ 0 at h
    simpa [inflate, eq_comm] using h
  · have h := ne (.inr (.inr e))
    change (if z (.inr (.inr e)) = z (.inl (.inr e)) then (1 : F) else 0) ≠ 0 at h
    simpa [inflate, eq_comm] using h

/-- Any nonzero assignment agrees on both halves of every subdivided
edge, so it comes from a unique assignment of the original edges. -/
theorem eval_normalized : G.normalized.eval x y = G.eval x y := by
  classical
  unfold eval
  let _ : DecidableEq G.End := fun _ _ => Classical.propDecidable _
  let e : (G.E → Bool) ↪ (G.End → Bool) := ⟨G.inflate x y,
    fun _ _ h => funext (fun i => congrFun h (.inl (.inr i)))⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
  · exact Finset.sum_congr rfl (fun s _ => G.product_inflate x y s)
  · intro z _ h
    by_contra hn
    obtain ⟨s, rfl⟩ := G.exists_inflate x y z hn
    exact h (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩)

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

/-! # Contracting a self-loop inside its station's table -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Finset
open scoped Classical

variable {F : Type}
variable {a b : Wire}
variable (G : Diagram F a b)

variable [Field F]

end OAI.LinearAlgebra.MatrixExponent.Diagram
end
