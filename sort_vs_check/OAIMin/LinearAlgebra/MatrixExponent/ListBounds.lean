import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounds on independent lists

Here `P w t m` means that the `t`-fold tensor power at width `w` admits
an exact realization of size `m`. The three premises only use this family.
-/

namespace OAI.LinearAlgebra.MatrixExponent
open Filter

/-- A list contains `2^w` records, each with `2*w` bits. -/
def listBits (w : ℕ) : ℕ := 2 * w * 2 ^ w

end OAI.LinearAlgebra.MatrixExponent
