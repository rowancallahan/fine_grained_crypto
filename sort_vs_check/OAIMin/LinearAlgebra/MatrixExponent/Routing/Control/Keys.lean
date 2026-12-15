import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Group.Subgroup.Pointwise
import OAIMin.LinearAlgebra.MatrixExponent.Routing.Packets

/-!
# Ordering disjoint blocks by local keys

Only the keys of nonempty blocks need to be distinct. In particular
unused centers do not need to be globally ordered.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Finset
variable {J : Type} [Fintype J] (v key : J → ℕ)

def offset (j : J) := ∑ i ∈ univ.filter (fun i => key i < key j), v i

private theorem offset_le (j : J) (A : Finset J) (hA : ∀ i, key i ≤ key j → i ∈ A) :
    offset v key j + v j ≤ ∑ i ∈ A, v i := by
  classical
  let S := univ.filter fun i => key i < key j
  have he : j ∉ S := by simp [S]
  have hs : insert j S ⊆ A := insert_subset (hA j le_rfl)
    (fun i hi => hA i (mem_filter.mp hi).2.le)
  have h := sum_le_sum_of_subset (f := v) hs
  rw [sum_insert he, add_comm] at h
  exact h

def offsetIndex (u : Σ j, Fin (v j)) : Fin (∑ i, v i) :=
  ⟨offset v key u.1 + u.2.val,
    (Nat.add_lt_add_left u.2.isLt _).trans_le (offset_le v key u.1 univ (fun i _ => mem_univ i))⟩

theorem offset_lt {u z : Σ j, Fin (v j)} (h : key u.1 < key z.1) :
    offsetIndex v key u < offsetIndex v key z := by
  have e : offset v key u.1 + v u.1 ≤ offset v key z.1 :=
    offset_le v key _ _ fun i hi => mem_filter.mpr ⟨mem_univ _, hi.trans_lt h⟩
  exact ((Nat.add_lt_add_left u.2.isLt _).trans_le e).trans_le (Nat.le_add_right _ _)

def Ordered : Prop := ∀ i j, v i ≠ 0 → v j ≠ 0 → key i = key j → i = j

def pack (h : Ordered v key) : (Σ j, Fin (v j)) ≃ Fin (∑ i, v i) :=
  Equiv.ofBijective (offsetIndex v key) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    have hk : key i = key j := by
      rcases lt_trichotomy (key i) (key j) with h | h | h
      · exact ((offset_lt v key (u := ⟨i, x⟩) (z := ⟨j, y⟩) h).ne he).elim
      · exact h
      · exact ((offset_lt v key (u := ⟨j, y⟩) (z := ⟨i, x⟩) h).ne he.symm).elim
    have hij := h i j (Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt))
      (Nat.ne_of_gt (Nat.zero_lt_of_lt y.isLt)) hk
    subst j
    exact congrArg (fun t : Fin (v i) => (⟨i, t⟩ : Σ j, Fin (v j)))
      (Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))))

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Addressing overlapping action balls

Two centers are neighbors precisely when they differ by a product
of two radius words, one inverted. A fixed list enumerates these
products, and its first occurrence of each label is used.
-/

/-!
# The control metadata uses only a bounded orbit diagram

In particular, comparing two request tuples does not require forming
an array indexed by every possible tuple of global labels.
-/

/-!
# A bounded local transcript of a whole schedule

A transcript records the initial stocks, the successive decisions
and the stocks after each round. The initial state and the local
update tests characterize the image of the branch encoding.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}

namespace Atlas
variable (a : Atlas N A M ρ) (m R : ℕ) (s : Shape N)

abbrev Timeline : ℕ → Type 1
  | 0 => ULift (s.Req A → Fin (R + 1))
  | k + 1 => (s.Req A → Fin (R + 1)) × a.Record s m × Timeline k

instance finiteTimeline (k : ℕ) : Finite (a.Timeline m R s k) := by
  have _ : Finite (a.Record s m) := inferInstance
  induction k with
  | zero => unfold Timeline; infer_instance
  | succ k ih => unfold Timeline; infer_instance

end Atlas

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Local allocation of copies

A request is held at the same home by all its users. Their common
ordering is given by the list of neighbors at that home.
-/

/-!
# Designating one supplier per request

Use the first center in the common order at the request's home.
After this choice the route itself is fixed by the local shape.
-/

/-!
# Computing allocation keys from local orbit observations
-/

