import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Wide
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Defs

/-!
# The two compression scales

A wide network counts stations and all their ports. A trivalent network
counts stations and exposed ports. Tables of arity above three must come
from a finite dictionary. The stages may use different dictionary limits
but must all work over the same field.
-/

namespace OAI.LinearAlgebra.MatrixExponent
open Filter

/-- Trivalent size of an exact tensor power with independent exterior bits. -/
def PowerSize {F : Type} [Field F] {a b : Wire} (k : Val a → Val b → F) (d m : ℕ) : Prop :=
  ∃ v, Net F (copies a d) (copies b d) (power k d) v ∧ m = v + d * (wd a + wd b)

end OAI.LinearAlgebra.MatrixExponent
