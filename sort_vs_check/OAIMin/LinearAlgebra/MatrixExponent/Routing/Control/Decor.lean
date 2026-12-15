import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.Pi
import OAIMin.LinearAlgebra.MatrixExponent.Routing.Round
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Place
import OAIMin.LinearAlgebra.MatrixExponent.Prices.Space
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
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Semiring
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Rank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Jacobson.Ring
import OAIMin.LinearAlgebra.MatrixExponent.Spectrum.Comparison
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Transport

/-!
# Finite observations of a pointed group action

A query compares the labels obtained by two fixed actions on the
center. A function of finitely many such comparisons is local. This
property is preserved by finite tuples and by moving the center.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical

namespace Root

variable {G : Type}
variable [Group G]
variable {X Y : Type*}

end Root
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Local observations with an input record at each site
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical

namespace Decor

variable {G : Type}
variable [Group G]
variable {q : ℕ}
variable {X Y : Type*}

end Decor
end OAI.LinearAlgebra.MatrixExponent.Routing
end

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

variable {B S K : Type}
variable [Fintype B]
variable [Fintype S]
variable [Field K]

variable [DecidableEq B]
variable [DecidableEq S]
variable (b : BallShape B)
variable (A : Finset (Tensor K S))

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

variable {K S : Type}
variable [Field K]
variable [Fintype S]
variable [DecidableEq S]

abbrev Shape (N : ℕ) := Σ n : Fin (N + 1), BallShape (Fin n.val)

namespace Shape
variable {N : ℕ}
variable (b : Shape N)
variable (A : Finset (Tensor K S))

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

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Proposal

open Spectral
open Stock
open Finset

variable {K S B I E J : Type}
variable [Field K]
variable [Fintype S]
variable [Fintype B]
variable [DecidableEq S]
variable [DecidableEq B]
variable [Nonempty S]
variable [Fintype I]
variable [Fintype E]
variable [Fintype J]
variable [DecidableEq I]
variable [DecidableEq E]
variable [DecidableEq J]
variable {T : J → Tensor K S}
variable {H : ℝ}

end OAI.LinearAlgebra.MatrixExponent.Routing.Proposal
end

/-!
# Reindexing a local price test on the coordinates of a ball
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.BallShape

open Spectral
open scoped Classical

variable {K S I B : Type}
variable [Field K]
variable [Fintype S]
variable [DecidableEq S]
variable [DecidableEq I]
variable [Fintype B]
variable [DecidableEq B]
variable {V : Finset I}

variable (A : Finset (Tensor K S))
variable (b : BallShape B)
variable (e : V ≃ B)

end OAI.LinearAlgebra.MatrixExponent.Routing.BallShape
end

/-!
# Requests across a family of overlapping balls

A tuple occurring at two centers names the same request. Core links
may be counted separately for each center. A site of a tuple gives
an anchor bounding the number of centers that can alter its stock.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical

namespace Market

variable {K I S : Type}
variable [Field K]
variable [Fintype I]
variable [DecidableEq I]
variable [Fintype S]
variable [DecidableEq S]
variable {N : ℕ}

variable (b : Market I N)
variable (A : Finset (Tensor K S))

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Placing all the selected trades

No greedy packing is needed for the stock bound: each request has a
home site, and only centers whose balls contain that site can affect it.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Market
open Spectral
open scoped Classical

variable {K I S : Type}
variable [Field K]
variable [Fintype I]
variable [DecidableEq I]
variable [Fintype S]
variable [DecidableEq S]
variable {N : ℕ}
variable {M ρ : ℝ}
variable (b : Market I N)
variable (A : Finset (Tensor K S))

variable {A}

end OAI.LinearAlgebra.MatrixExponent.Routing.Market
end

/-!
# Choosing a chart by local observations only

A chart lists a word representing each site of the ball. Its validity
is a finite test of equalities between words at the center. Choosing
from the legal charts therefore needs only a fixed table.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical Pointwise

variable {G : Type}
variable [Group G]
variable (H : Finset G)
variable (r : ℕ)

namespace Board
variable {H r}

variable (H)
variable (hH : 1 ∈ H)
variable (r)
variable (g : G)
variable (hg : g ∈ H ^ r)

end Board
end OAI.LinearAlgebra.MatrixExponent.Routing
end
