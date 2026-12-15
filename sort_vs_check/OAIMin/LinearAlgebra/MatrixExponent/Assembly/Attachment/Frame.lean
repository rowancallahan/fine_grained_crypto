import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Frame
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Serial

/-!
# Keeping frozen tables while the core moves

A second local record contains the full border and the tether endpoints.
Host addresses and the block number are shared with the core record. The
first station slot is reserved for the core, even if it is empty.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open Packing

structure Attachment {F : Type} (D : Template F) where
  k : ℕ
  e : ℕ
  ℓ : ℕ
  decode : B ℓ → Pattern F D.scheme.d k e
  live : B ℓ → B k → Bool
  charge : B ℓ → B k → ℝ
  coreSpan : B D.scheme.e ↪ B e

namespace Attachment

variable {F T : Type}
variable {D : Template F}
variable (A : Attachment D)

variable [Field F]
variable [Fintype T]
variable {x y a b : Wire}
variable {u : ℕ}
variable {L : Fringe x y T}
variable (r : A.format.obj)
variable (G : HostNet F L D.scheme.h u)
variable (Z : Border F T a b x y)

variable {r G Z A}

end Attachment
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Common stage boundary while the border is retained -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing
open Coloring

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable (A : Attachment D)
variable (x y : Wire)
variable (u height : ℕ)

namespace Data
variable {A x y u height}
variable (X : Data A x y u)

end Data

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end
