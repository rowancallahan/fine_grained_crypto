import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Prepare.Contacts
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Prepare.Parcel
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Serial
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Route.Restore
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Frame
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
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fin.Tuple.Basic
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.BigOperators
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Pad
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Normalize
import OAIMin.LinearAlgebra.MatrixExponent.Processor.Labels
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Restore.Spans
import Mathlib.Data.List.NodupEquivFin
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Occupancy
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.AppendAddress
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Compute
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Route.Choices
import Mathlib.Data.Finset.Image
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Select
import Batteries.Tactic.OpenPrivate
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.Vector
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Reset.Child.Follow
import OAIMin.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Hop
import OAIMin.LinearAlgebra.MatrixExponent.BatchDescent.Trail.One
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Template.Presents

/-! # Preparing the common pattern and host chart for local concentration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open Packing
open Rounds
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable (D : Template F)

structure Binning (a H T R : ℕ) (θ : ℝ) : Prop where
  ha : a < D.scheme.h
  hH : (4 * 5) ^ 300 < H
  hT : 0 < T
  hR : 0 < R
  hRT : R * H ^ 2 ≤ T
  floor : 0 < θ

namespace Binning
variable {D}
variable {a H T R : ℕ}
variable {θ L : ℝ}
variable (B : D.Binning a H T R θ)

omit [Field F] in
theorem pos (B : D.Binning a H T R θ) : 0 < H := (Nat.zero_le _).trans_lt B.hH

abbrev depth (_ : D.Binning a H T R θ) := Presents.Plan.depth H θ
abbrev raw := Parcel.scheme D.scheme (D.childM a) (D.childD a 5) a (Sheet.slots H) B.depth
abbrev target := B.raw.padded R
abbrev frame (r : D.format.obj) := D.childFrame a B.ha 5 H T r B.pos B.depth
abbrev data (r : D.format.obj) : B.target.format.obj := Parcel.encode D.scheme (B.frame r)

variable {r : D.format.obj}
variable {P : Rounds.Board F x y D.scheme.h}
variable (p : D.Presents r P)

namespace Trial
variable {B p}
variable (t : B.Trial p L)

end Trial
end Binning
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Size of the grouped station records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable {a H T R : ℕ}
variable {θ : ℝ}
variable (b : D.Binning a H T R θ)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-!
# Recovering the predecessor of an exterior span

The new host address includes the old host as a prefix. Within
that host the active-row rank determines the old suffix and the
span number retains the old stub.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring
open Packing
open Rounds
open BatchDescent
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {D : Template F}
variable {a H T R : ℕ}
variable {θ L : ℝ}
variable (b : D.Binning a H T R θ)

local notation "n" => D.scheme.h - a
local notation "parent" => Match.rowIndex D.scheme.m (n + 1)

def pointer (q : (D.Sheet n).obj) (z : B (n + 1)) (l : B a) (e : B b.target.e) : Option (B 0 × Trail.Stub D.scheme) :=
  let u := (Parcel.index b.depth D.scheme.e).symm ((Pattern.tag b.raw.e).symm e).2
  (Sheet.find D q b.depth z u.2.1).map (fun j => (0, D.position a b.ha.le l j, 0, u.2.2))

def marked (q : (D.Sheet n).obj) (z : B (n + 1)) (l : B a) (s : B b.target.ℓ)
    (v : B b.target.k) (e : B b.target.e) :=
  if 0 < (b.target.decode s).width v e ∧ (b.target.decode s).peer v e = none
  then b.pointer q z l e else none

def move (r : D.format.obj) : Trail.Move D.scheme b.target 0 where
  nav i _ := (parent i).1
  read q :=
    let i := parent q.1.1
    b.marked (D.sheet a b.ha 5 H T r i.1 q.1.2.1) i.2 q.1.2.1 ((b.data r q.1.1).2 q.1.2.1)
      q.1.2.2 q.2

theorem read_eq (r : D.format.obj) (q : b.target.Span) :
    (b.move r).read q =
      if 0 < b.target.width (b.data r) q ∧ b.target.peer (b.data r) q = none then
        b.pointer (D.sheet a b.ha 5 H T r (parent q.1.1).1 q.1.2.1) (parent q.1.1).2 q.1.2.1 q.2
      else none := by
  simp only [move, marked, Scheme.width, Scheme.peer, Scheme.pattern, Option.map_eq_none_iff]

namespace Trial
variable {b}
variable {r : D.format.obj}
variable {P : Rounds.Board F x y D.scheme.h}
variable {p : D.Presents r P}
variable (t : b.Trial p L)

end Trial
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-! # Grouping and padding do not increase the set of origins at a host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring
open Packing
open Rounds
open BatchDescent
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {D : Template F}
variable {a H T R : ℕ}
variable {θ L : ℝ}
variable (b : D.Binning a H T R θ)

namespace Trial
variable {b}
variable {r : D.format.obj}
variable {P : Rounds.Board F x y D.scheme.h}
variable {p : D.Presents r P}
variable (t : b.Trial p L)

variable {h u : ℕ}
variable {Q : Rounds.Board F (copies x (2 ^ h * u)) (copies y (2 ^ h * u)) D.scheme.h}
variable {q : D.Presents r Q}
variable (s : b.Trial q L)

end Trial
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end

/-!
# Host status and the exact one-step graph

Routing uses the third neighborhood. The shorter list of actual
neighbors is marked in this list by a Boolean column per host.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
open Coloring
open Packing
open Rounds
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable {a H T R : ℕ}
variable {θ : ℝ}
variable (b : D.Binning a H T R θ)
local notation "n" => D.scheme.h - a
local notation "m" => b.target.m
local notation "d" => b.target.d

namespace Trial
variable {b}
variable {x y : Wire}
variable {L : ℝ}
variable {r : D.format.obj}
variable {P : Rounds.Board F x y D.scheme.h}
variable {p : D.Presents r P}
variable (t : b.Trial p L)
variable (q : ℕ)

local notation "host" => (Input.HostChart.host (t.atlas q))
local notation "nav" => (Input.HostChart.graph (t.atlas q))

end Trial
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Binning
end
