import OAIMin.LinearAlgebra.MatrixExponent.FunctionNetwork

/-!
# Testing a sorted list for duplicates

Each internal node checks the boundary between its two sublists. Even
copying the input at every level costs only a logarithmic factor.
-/

namespace OAI.LinearAlgebra.MatrixExponent

variable {a : Wire}

theorem wd_tree (w : ℕ) (a : Wire) : wd (tree w a) = 2 ^ w * wd a := by
  induction w with
  | zero => simp [tree]
  | succ w ih =>
    change wd (tree w a) + wd (tree w a) = _
    rw [ih, pow_succ]
    ring

variable [LinearOrder (Val a)]

end OAI.LinearAlgebra.MatrixExponent
