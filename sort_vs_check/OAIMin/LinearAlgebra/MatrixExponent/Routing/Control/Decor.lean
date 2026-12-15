import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Jacobson.Ring
import OAIMin.LinearAlgebra.MatrixExponent.Routing.Round
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Place

/-!
# Finite observations of a pointed group action

A query compares the labels obtained by two fixed actions on the
center. A function of finitely many such comparisons is local. This
property is preserved by finite tuples and by moving the center.
-/

/-!
# Local observations with an input record at each site
-/

/-!
# Commodities local to a single ball

A shape records the endpoints of a payload and the available core
links. Extra commodities range over all placements of finitely many
tensor types. The core links are supplies only.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped Classical

structure BallShape (B : Type) where
  src : B
  dst : B
  edges : Finset (B × B)
  flip : ∀ a b, (a, b) ∈ edges → (b, a) ∈ edges
  connected : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ edges) a b

namespace BallShape

variable {B S K : Type} [Fintype B] [Fintype S] [Field K]

variable [DecidableEq B] [DecidableEq S] (b : BallShape B) (A : Finset (Tensor K S))

abbrev Requests (B : Type) (A : Finset (Tensor K S)) := Option ((S → B) × Fin A.card)
abbrev Goods := Requests B A ⊕ b.edges

def tensor : b.Goods A → Tensor K B
  | .inl none => Tensor.wire K b.src b.dst 2
  | .inl (some (z, i)) => Tensor.place z (A.equivFin.symm i).val
  | .inr e => Tensor.wire K e.val.1 e.val.2 2

def demands : Finset (b.Goods A) := Finset.univ.map Function.Embedding.inl
end BallShape
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# One finite menu for all shapes of bounded order
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped Classical

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]

abbrev Shape (N : ℕ) := Σ n : Fin (N + 1), BallShape (Fin n.val)

namespace Shape
variable {N : ℕ} (b : Shape N) (A : Finset (Tensor K S))

abbrev Move := Proposal (b.2.tensor A) b.2.edges.card

def small (C : ℕ) (q : b.Move A) : Prop :=
  q.move.block ≤ C ∧ ∀ j, ∑ i, q.move.count j i ≤ C

end Shape

structure Atlas (N : ℕ) (A : Finset (Tensor K S)) (M ρ : ℝ) where
  menu : (b : Shape N) → Finset (b.Move A)
  margin : ℝ
  positive : 0 < margin
  capacity : ℕ
  small : ∀ b, ∀ q ∈ menu b, b.small A capacity q
  detect : ∀ b, ∀ p ∈ Set.Icc 0 (fun _ => M), NearPrices (b.2.tensor A) (b.2.demands A) ρ p ∨
    ∃ q ∈ menu b, q.demand ⊆ b.2.demands A ∧ q.demand.Nonempty ∧ q.Works margin p

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! # Placing local trades across a larger set of sites -/

/-!
# Reindexing a local price test on the coordinates of a ball
-/

/-!
# Requests across a family of overlapping balls

A tuple occurring at two centers names the same request. Core links
may be counted separately for each center. A site of a tuple gives
an anchor bounding the number of centers that can alter its stock.
-/

/-!
# Placing all the selected trades

No greedy packing is needed for the stock bound: each request has a
home site, and only centers whose balls contain that site can affect it.
-/

/-!
# Choosing a chart by local observations only

A chart lists a word representing each site of the ball. Its validity
is a finite test of equalities between words at the center. Choosing
from the legal charts therefore needs only a fixed table.
-/

