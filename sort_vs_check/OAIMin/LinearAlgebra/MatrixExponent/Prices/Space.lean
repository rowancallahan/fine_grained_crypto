import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Transport
import OAIMin.LinearAlgebra.MatrixExponent.Spectrum.Comparison
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Place
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import OAIMin.LinearAlgebra.MatrixExponent.Prices.Padding
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import OAIMin.LinearAlgebra.TensorSpectrum.Multiplicative.Character
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Rank

/-!
# Compactness of ordinary prices of bounded scale

We use base-two logarithms. A zero input is assigned a dummy value
of zero, common to every price. It therefore gives no information
in equality or continuity tests.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
open Set
open scoped NNReal

variable {K S : Type}
variable [Field K]
variable [Fintype S]

def values (d : ℝ) (f : Tensor K S →+* ℝ) (A : Tensor K S) : ℝ :=
  d * (Real.log (f A) / Real.log 2)

variable (K S) in
def ordinary (D : ℝ) : Set (Tensor K S → ℝ) :=
  {P | ∃ d ∈ Icc 0 D, ∃ f : Tensor K S →+* ℝ, Monotone f ∧ P = values d f}

variable [Nonempty S]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

section
/-!
# Compatible realizations of a finite price placement

A witness on the enlarged marking can have a different scale. Its
scale bound comes from the diameter and the number of names.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral

variable {K S T : Type}
variable [Field K]
variable [Fintype S]
variable [DecidableEq S]
variable [Nonempty S]
variable {Y : Type*}
variable [MetricSpace Y]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! # Preservation of shared labels and wire distances under extension -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S : Type}
variable [Field K]
variable [Fintype S]
variable [DecidableEq S]
variable [Nonempty S]
variable (U : Type)
variable [Fintype U]
variable [DecidableEq U]

variable {U}

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-!
# Simultaneous geodesic placement

Fold all new sites onto the first and then the second endpoints.
One extension interpolates these evaluations from above. The triangle
inequality forces equality on each of the prescribed endpoint distances.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S U : Type}
variable [Field K]
variable [Fintype S]
variable [DecidableEq S]
variable [Fintype U]
variable [DecidableEq U]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end
