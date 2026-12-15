import Mathlib.FieldTheory.Finiteness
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Perm.ViaEmbedding
import OAIMin.LinearAlgebra.MatrixExponent.Routing.Control.Decor

/-!
# Replicating each request at the centers that can use it
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type}
variable [Field K]
variable [Fintype S]
variable [DecidableEq S]
variable [Fintype I]
variable [DecidableEq I]
variable {N : ℕ}
variable (A : Finset (Tensor K S))

namespace Shape

abbrev Req (s : Shape N) := BallShape.Requests (Fin s.1.val) A

end Shape

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Unique finite descriptions of the outcomes of a policy round

Only active centers have an outcome. At each center the local prices
determine the active menu entry. Its histogram, or a unique inactive
marker, records the branch without adding multiplicity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)} (a : Atlas N A M ρ)

namespace Atlas

abbrev Branch (s : Shape N) (m : ℕ) (q : a.menu s) :=
  ↥(histograms q.val.move.letter (m + Fintype.card q.val.move.letter))

abbrev Record (s : Shape N) (m : ℕ) := Option (Σ q : a.menu s, a.Branch s m q)

end Atlas

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Updating a replicated stock from local records

Only the request coincidences between neighboring centers are used.
The order or naming of the global requests is immaterial.
-/

/-!
# Checking one policy round with no spurious outcomes
-/

/-!
# An action-independent alphabet for one round

Only neighbor addresses and coincidence masks depend on the number
of centers. The local trade and its replay use a fixed finite table.
-/

/-!
# Packing the fixed groups for a hop

Round the common group size up to a power of two. This wastes at
most a factor of two, and allows the smaller groups to be packed
whole into dyadic groups of the prescribed capacity.
-/

