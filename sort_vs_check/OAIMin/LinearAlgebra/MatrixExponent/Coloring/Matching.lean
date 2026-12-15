import OAIMin.LinearAlgebra.MatrixExponent.Coloring.Shift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A perfect matching at arbitrary positive degree

Enlarge the edge array by one bit. Its second half contains a fixed
dummy matching of the supported vertices. Give each real and dummy
edge the quotient and remainder, respectively, when a power of two
is divided by the degree. Repeated halving deletes every dummy edge.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {h k : ℕ}

def halves (h : ℕ) : Fin (2 ^ h) ⊕ Fin (2 ^ h) ≃ Fin (2 ^ (h + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

variable {S : Finset (Fin (2 ^ k))}
variable {d : ℕ}
variable {L R : Fin (2 ^ h) → Fin (2 ^ k)}
variable {x : Fin (2 ^ h) → Bool}

end OAI.LinearAlgebra.MatrixExponent.Coloring
