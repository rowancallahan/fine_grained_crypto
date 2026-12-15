import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fintype
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import OAIMin.LinearAlgebra.MatrixExponent.Prices.Space

/-!
# Local substitutions including selector cost

The alphabet of offers stays fixed as the common rate is multiplied.
The constant from strict spectral comparison is absorbed later, by
repeating the entire construction. Even a unary selector for each
letter then fits in the strict margin.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped NNReal

variable {K S I J : Type} [Field K] [Fintype S] [Nonempty S]

/-- A direct sum of words in supplies restricts to a block of demands.
A selector chooses a summand. Its transmission costs at most `H` per bit. -/
structure Replacement (D : Tensor K S) (T : I → Tensor K S)
    (p : I → ℝ) (L H : ℝ) where
  block : ℕ
  positive : 0 < block
  letter : Type
  [finiteLetter : Fintype letter]
  length : ℕ
  bits : ℕ
  fits : Fintype.card letter ≤ 2 ^ bits
  good : letter → Fin length → I
  count : letter → Fin length → ℕ
  cheaper : ∀ j, (∑ i, (count j i : ℝ) * p (good j i)) + bits * H < block * L
  covers : D ^ block ≤ ∑ j, ∏ i, T (good j i) ^ count j i

attribute [instance] Replacement.finiteLetter

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# A finite menu of local substitutions

Prices may vary on a compact set. Only coordinates of positive price
are demanded. Strict bounds for the selected demands and all branches
persist on an open neighborhood of the original price vector.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral Set

variable {K S I : Type} [Field K] [Fintype S]

structure Proposal (T : I → Tensor K S) (H : ℝ) where
  demand : Finset I
  posted : I → ℝ
  move : Replacement (∏ i ∈ demand, T i) T posted (∑ i ∈ demand, posted i) H

variable {T : I → Tensor K S} {H : ℝ}

namespace Proposal

def cost (q : Proposal T H) (j : q.move.letter) (p : I → ℝ) : ℝ :=
  (∑ i, (q.move.count j i : ℝ) * p (q.move.good j i)) + q.move.bits * H

def Works (q : Proposal T H) (δ : ℝ) (p : I → ℝ) : Prop :=
  (∀ i ∈ q.demand, δ < p i) ∧ ∀ j, q.cost j p < q.move.block * ((∑ i ∈ q.demand, p i) - δ)

end Proposal

variable [Nonempty S] [Nonempty I]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Local price tests with a tolerance

A near match is open in the posted prices, even with no scale bound.
On the compact remainder the finite menu gives a uniform improvement.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral Set

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S] [Fintype I]

def NearPrices (T : I → Tensor K S) (s : Finset I) (ρ : ℝ) (p : I → ℝ) : Prop :=
  ∃ P, (P = 0 ∨ ∃ D, P ∈ Tensor.ordinary K S D) ∧
    (∀ i, P (T i) < p i + ρ) ∧ ∀ i ∈ s, |p i - P (T i)| < ρ

variable [DecidableEq S]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Repeating a local substitution at a fixed inventory

Only the histogram remains in the outer sum. Sending a selector at
every repetition suffices to pay for all words with that histogram.
The outer alphabet grows polynomially in the repetition count.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Finset
open Spectral
def histograms (A : Type) [Fintype A] (m : ℕ) : Finset (A → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : A => range (m + 1))).filter (fun t => ∑ i, t i = m)

variable {K S I : Type} [Field K] [Fintype S] [Nonempty S]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! # An inventory change with an outcome-dependent supply -/

/-! # Posting a batch of local orders to a shared inventory -/

/-!
# Simultaneous inventory changes

Bounded overlap suffices. A smaller batch per center allows all
selected centers to act simultaneously, without choosing a packing.
-/

/-!
# Paying for an inventory protocol

Reserve the payload not yet injected. Injecting a tranche only changes
the accounting, since all reserved copies are present in the actual
inventory. Only interventions create branches. The initial account and
the saving per intervention give a uniform depth bound.
-/

