import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Volumes
import OAIMin.LinearAlgebra.MatrixExponent.Packing.RestoreCost
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Replacement
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Boundary
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.History.FaceNames
import OAIMin.LinearAlgebra.MatrixExponent.Rounds.Bins
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Projection
import OAIMin.LinearAlgebra.MatrixExponent.Packing.FieldLift
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Suffix
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Frame
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Pad
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Log
import OAIMin.LinearAlgebra.MatrixExponent.Packing.TetherHost
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Finite.Extension
import OAIMin.LinearAlgebra.MatrixExponent.Shaving.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Beat
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Present
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Reset.Child.Follow
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.AppendAddress
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Attachment.Frame
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Match.Reciprocal
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Hold
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Compute
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
import Mathlib.GroupTheory.Perm.ViaEmbedding
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.VectorSort
import OAIMin.LinearAlgebra.MatrixExponent.Tagged.SortBack
import OAIMin.LinearAlgebra.MatrixExponent.Install.Weight
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Route.Restore
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Route.Choices
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.Vector
import Mathlib.Data.Fin.VecNotation
import OAIMin.LinearAlgebra.MatrixExponent.Install.Products
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Seats
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Route.Packets
import OAIMin.LinearAlgebra.MatrixExponent.Control.BucketNet
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.Add
import Mathlib.Algebra.Group.Fin.Basic
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Serial
import OAIMin.LinearAlgebra.MatrixExponent.Routing.Control.Keys
import OAIMin.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact
import OAIMin.LinearAlgebra.MatrixExponent.Rounds.Contraction.Access
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Template.Sweep
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.History.Reads
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.SpanSupplies
import OAIMin.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Hop
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Field.Basic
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
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.AdjoinRoot
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Path
import Mathlib.Data.Fin.Tuple.Basic
import OAIMin.LinearAlgebra.MatrixExponent.Prices.Space
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.History.BoardPush
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Select
import Mathlib.Order.Interval.Finset.Fin
import OAIMin.LinearAlgebra.MatrixExponent.BatchDescent.Sweep
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Template.Issue
import OAIMin.LinearAlgebra.MatrixExponent.BatchDescent.Trail.TraceNet

/-! # Restarting a controlled round with bounded degree and load -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing
open Finset
open Rounds
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable {A : Attachment D}
variable {a b : Wire}
variable {N r s u : ℕ}
variable (X : Data A N r s u a b)

namespace Data

end Data

variable {I : Type 1}
variable (xs : I → Data A N r s u a b)
variable (t : ℕ)
variable (cap : ∀ i v, (xs i).board.diagram.arity v ≤ 2 ^ t)
local notation "P" => result A N r s u

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Commands for the exterior spans of a restored board -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable (A : Attachment D)
variable (N r s : ℕ)
local notation "S" => A.scheme
local notation "z" => bits r s (Tether.width N r s)

namespace Data
variable {A N r s}
variable {a b : Wire}
variable {u : ℕ}
variable (X : Data A N r s u a b)
local notation "U" => Template.scheme (result A N r s u)
local notation "R" => A.rows X.raw

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Reading the source and destination headers at every active span -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable {A : Attachment D}
variable {N r s u : ℕ}
variable {a b : Wire}
variable (X : Data A N r s u a b)
variable (w : ℕ)
local notation "z" => bits r s (Tether.width N r s)
local notation "S" => A.scheme
local notation "R" => A.rows X.raw
local notation "n" => lineBits A
local notation "g" => program A N r s w
local notation "f" => shift A N r s u X.raw

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # The emitted contact rows realize the named exterior bijection -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable {A : Attachment D}
variable {N r s u : ℕ}
variable {a b : Wire}
variable (X : Data A N r s u a b)
local notation "z" => bits r s (Tether.width N r s)
local notation "S" => A.scheme
local notation "U" => Template.scheme (result A N r s u)
local notation "R" => A.rows X.raw

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # Joint computation of restored records and exterior commands -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable (A : Attachment D)
variable (N r s w : ℕ)
local notation "p" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h

variable {A N r s w}
variable {u : ℕ}
variable {a b : Wire}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # The separate costs of long host addresses and short block records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable (A : Attachment D)
variable (N r s : ℕ)
local notation "l" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h
local notation "d" => D.scheme.d
local notation "L" => (script A.scheme)
local notation "a" => A.ℓ

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-!
# The three parts of the restoration cost

Charge the long addresses per host, the label arithmetic per
occurrence, and the actual boundary transfer per exterior bit.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing
open Rounds.Contraction

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable (A : Attachment D)
variable (N r s : ℕ)
local notation "l" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h
local notation "d" => D.scheme.d
local notation "n" => lineBits A

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Uniform parameters for the cost of restoring an attached core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing
open Rounds.Contraction

structure Measure where
  F : Type
  [field : Field F]
  D : Template F
  A : Attachment D
  N : ℕ
  r : ℕ
  s : ℕ
  c : Prices F
  w : ℕ
  fst : ℕ
  snd : ℕ

attribute [instance] Measure.field

namespace Measure
open BatchDescent.Phase

variable (i : Measure)
def short := i.outer + (i.A.ℓ + i.D.scheme.ℓ + i.D.count) +
  2 ^ i.d + 2 ^ i.n + 2 ^ i.l + Install.localCost (2 ^ i.d + (2 + i.d + i.l))
variable {f : Measure → ℕ}

end Measure
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Uniform polynomial overhead of short records and long addresses -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
open BatchDescent.Phase
open Coloring

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
end

/-! # Uniform gate and network bounds for degree restoration -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
open BatchDescent.Phase
open Rounds.Contraction

variable (i : Measure)

private theorem certificate : ∃ j, ∀ (i : Measure) u a b,
    stageCost i.A i.N i.r i.s u i.w a b i.fst i.snd i.c ≤
      2 ^ i.m * i.host j + 2 ^ (i.m + i.h) * i.block j + (wd a + wd b) * (2 * i.outer ^ j) := by
  obtain ⟨j, hj⟩ := Prices.shipment_bound
  refine ⟨j, fun i u a b => ?_⟩
  let n := (result i.A i.N i.r i.s u).format.width
  let B := Attachment.volume a b
  let S := i.outer
  let T := S + i.m + (i.m + i.l) + i.c.w + i.c.w ^ i.c.power
  have he := hj i.F i.c n i.m (B i.m) i.fst (i.m + i.l) (B (i.m + i.l)) (i.h + i.snd) i.l i.w (i.h + i.n)
  let N := (2 ^ i.m + 2 ^ (i.m + i.l)) * 2 ^ i.l
  have h : i.c.shipment n i.m (B i.m) i.fst (i.m + i.l) (B (i.m + i.l)) (i.h + i.snd) i.l i.w (i.h + i.n) ≤
      4 * n + N * (i.long ^ j + 2 ^ (i.h + i.n) * S ^ j) + (B i.m + B (i.m + i.l)) * S ^ j := by
    refine he.trans ?_
    change 4 * n + N * (T ^ j + 2 ^ (i.h + i.n) * S ^ j) + (B i.m + B (i.m + i.l)) * S ^ j ≤ _
    have : T ≤ i.long := by unfold T S long; gcongr; exact i.small
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.pow_le_pow_left this _) _)) _) _
  have cost := price i.A i.N i.r i.s u i.w i.c
  unfold stageCost
  dsimp only
  refine (Nat.add_le_add_left h _).trans ?_
  rw [← add_assoc, ← add_assoc]
  refine (Nat.add_le_add_right (Nat.add_le_add_right cost _) _).trans_eq ?_
  unfold N B S host block Attachment.volume
  simp only [pow_add]
  ring

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Measure
end

/-! # Composing the restoration controller and the payload network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing
open Rounds.Contraction

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable (A : Attachment D)
variable (N r s u w : ℕ)
variable (a b : Wire)
variable (k t : ℕ)
local notation "l" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h
local notation "vol" => Attachment.volume a b
local notation "O" => result A N r s u

variable {A N r s u w a b k t}
variable (P : A.Data a b u → Prop)
variable (R : ∀ X : Input P k, Feasible X.val N r s)
variable (cap : ∀ (i : Input P k) (v : (R i).data.board.diagram.V), (R i).data.board.diagram.arity v ≤ 2 ^ t)
local notation "C" => channels A N r s a b k t

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end
