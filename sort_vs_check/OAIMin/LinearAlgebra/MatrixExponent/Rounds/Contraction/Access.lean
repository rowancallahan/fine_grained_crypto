import OAIMin.LinearAlgebra.MatrixExponent.Packing.Frame
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Normalize
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Pad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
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
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Semiring
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Rank
import Mathlib.RingTheory.Jacobson.Ring
import OAIMin.LinearAlgebra.MatrixExponent.Spectrum.Comparison
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Place
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Transport
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Chebyshev
import OAIMin.LinearAlgebra.MatrixExponent.Prices.Space
import Mathlib.Analysis.SpecificLimits.Normed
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
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Path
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
import OAIMin.LinearAlgebra.MatrixExponent.Prices.Padding
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import OAIMin.LinearAlgebra.TensorSpectrum.Multiplicative.Character
import Mathlib.Algebra.Polynomial.Eval.Defs
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Boundary
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Replacement
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sort
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Route.Restore
import Mathlib.FieldTheory.Finite.Basic
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Occupancy
import OAIMin.LinearAlgebra.MatrixExponent.Processor.Labels
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Restore.Spans
import Mathlib.Data.List.NodupEquivFin
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.AppendAddress
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Compute
import Mathlib.Data.Fintype.BigOperators
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Seats
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Serial
import OAIMin.LinearAlgebra.MatrixExponent.Rounds.Costs
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Select
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Extension
import OAIMin.LinearAlgebra.MatrixExponent.Shaving.Defs
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Attachment.Frame
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.History.FaceNames
import OAIMin.LinearAlgebra.MatrixExponent.Packing.RestoreCost
import OAIMin.LinearAlgebra.MatrixExponent.Radix.WideTag
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Prepare.Status

/-! # Retaining station identities when reducing a raw diagram -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Finset
open Packing
open scoped Classical

namespace Raw

variable {F : Type}
variable {x y : Wire}
variable {h D T g : ℕ}
variable {W : ℝ}
variable (Q : Raw F x y h D T g W)

variable [Field F]

end Raw

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {V : Type}
variable [Fintype V]
variable {h D T g : ℕ}
variable {W : ℝ}

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Preparing the parallel bundles for local concentration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset
open Packing
open scoped Classical

variable {F : Type}
variable {x y : Wire}
variable {h D T R g : ℕ}
variable {W : ℝ}

variable [Field F]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

/-! # Extending the geometric concentration estimates to arbitrary scales -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Finset
open Filter
open Packing
open scoped Classical

variable {F : Type}
variable {x y : Wire}
variable {h D T R g u C ℓ : ℕ}
variable {W : ℝ}

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # Returning to the arity scale before bundle padding -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Finset
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {h D T R r g u C d ℓ A : ℕ}
variable {W : ℝ}
variable (P : Input F x y h D T R g W)
variable (hr₀ : 0 < r)
variable (hD : 400 * (g + 1) ≤ D)
variable (hr : r * D ^ 2 ≤ 2 * T)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # The total frozen arity in a concentration summand -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Finset
open scoped Classical

variable {F : Type}
variable {x y : Wire}
variable {h D T R g u C d ℓ : ℕ}
variable {W : ℝ}
variable {P : Input F x y h D T R g W}
variable {Q : LocalTerm F x y h u}

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# Common record format for a family of round states

Different states may have different diagrams. A stage acts on their
encodings, allowing the controller to inspect the short records and
carry the exposed bits independently.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Assembly
open Coloring

structure Layer (F : Type) [Field F] (x y : Wire) where
  template : Template F
  volume : ℕ
  height : ℕ
  State : Type 1
  board : State → Board F x y template.scheme.h
  data : State → template.format.obj
  presents : ∀ i, template.Presents (data i) (board i)
  fits : ∀ i, template.scheme.Fits (data i).1 volume height

namespace Layer
variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable (P : Layer F x y)

end Layer
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-!
# An encoded contraction with a frozen border

Physical load and the exponent on the full degree are fixed before
choosing the degree of the input graph. Circuit exponents may depend
on this degree. The dependence of the new label width on the old
width is linear, so successive rounds can reuse the labels.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly
open Packing

variable {F : Type}
variable [Field F]
variable {T : Template F}
variable {x y : Wire}

structure Bound where
  load : ℝ
  width : ℝ
  mass : ℝ

structure Prices (F : Type) [Field F] where
  w : ℕ
  power : ℕ
  W : ℕ
  tag : ∀ j v, 1 ≤ j → j ≤ w → w ^ power ≤ v → ∃ s ≤ W * (2 ^ j * v), Radix.Tag F j v s

structure BorderLimit (F : Type) (x y : Wire) where
  denom : ℕ
  discount : ℕ
  cap : ℕ
  total : ℝ
  test : (C : Type) → [Fintype C] → (a b : Wire) → Fringe a b C → Border F C x y a b → Prop

variable {u v z : ℕ}
variable (A : Attachment T)
variable (L : BorderLimit F x y)

def base (r z payload : ℕ) :=
  100 + 2 ^ r + T.scheme.h + Nat.clog 2 (1 + z) + 2 ^ A.k + 2 ^ A.e + 2 ^ T.scheme.e + payload +
    Nat.clog 2 (1 + T.scheme.ℓ + A.ℓ)

def short (r z payload : ℕ) := base A r z payload + T.scheme.ℓ + A.ℓ + T.count

structure Input (P : Bound) (p : Prices F) (r b u v z payload d B K H : ℕ)
    (σ : ℝ) : Prop where
  units : u = b * v
  zpos : 0 < z
  vpos : z ≤ v
  load : (u : ℝ) ≤ P.load
  ceiling : P.load ≤ B * z
  denom : 0 < L.denom
  scale : L.denom ≤ B
  discount : 2 ^ L.discount ≤ B
  total : 0 ≤ L.total
  group : r ≤ T.scheme.h
  room : K ≤ 2 ^ r
  degree : T.scheme.d ≤ d
  full : T.full = true
  single : T.scheme.k = 0
  positive : 0 < H
  alphabet : Nat.clog 2 (Nat.card F) ≤ 2 ^ r
  four : 4 * T.scheme.h ≤ T.scheme.m
  small : (short A r z payload) ^ H ≤ T.scheme.m
  upper : 2 * T.scheme.m ≤ p.w
  width : 0 ≤ P.width
  mass : 0 ≤ P.mass
  history : P.mass + 2 * P.width ≤ L.cap
  slack : (K : ℝ) * P.load * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) ≤ σ * (2 : ℝ) ^ r

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Shorter payloads may use a padded tag above the price threshold -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
open Coloring
open Assembly

variable {F : Type}
variable [Field F]
variable (p : Prices F)

def fee (j v : ℕ) := 1000 * (1 + p.W) * 2 ^ j * (v + 1 + p.w ^ p.power)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
end

/-! # The common grouping for a layer of boards -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly
open Packing

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {a H T R : ℕ}
variable {θ L : ℝ}
variable (P : Layer F x y)
variable (b : P.template.Binning a H T R θ)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

/-! # A snapshot of the local inputs after grouping a layer -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly
open Packing

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {a H T R : ℕ}
variable {θ L : ℝ}
variable (P : Layer F x y)
variable (b : P.template.Binning a H T R θ)
variable (t : ∀ i, b.Trial (P.presents i) L)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end

/-! # A grouped input with the original one-step host graph marked -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
open Assembly
open Packing

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {a H T R : ℕ}
variable {θ L : ℝ}
variable (P : Layer F x y)
variable (b : P.template.Binning a H T R θ)
variable (t : ∀ i, b.Trial (P.presents i) L)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Layer
end
