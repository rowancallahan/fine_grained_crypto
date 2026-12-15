import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Wide

/-!
# Substitution in powered networks

Each replacement handles the same number of copies. Summing over the
internal bits of a bundle then factors as independent sums in each copy.
-/

namespace OAI.LinearAlgebra.MatrixExponent
variable {F : Type}
variable [Field F]
variable {a b c : Wire}

theorem power_comp (k : Val a → Val b → F) (l : Val b → Val c → F) (d : ℕ)
    (x : Val (copies a d)) (z : Val (copies c d)) :
    power (fun s t => ∑ y : Val b, k s y * l y t) d x z =
      ∑ y : Val (copies b d), power k d x y * power l d y z := by
  induction d with
  | zero => simp [power]
  | succ d ih =>
    rw [power, ih, Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro v _
    exact mul_mul_mul_comm _ _ _ _

end OAI.LinearAlgebra.MatrixExponent
