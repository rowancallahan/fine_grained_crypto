import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Template.Presents

/-!
# Keeping frozen tables while the core moves

A second local record contains the full border and the tether endpoints.
Host addresses and the block number are shared with the core record. The
first station slot is reserved for the core, even if it is empty.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing

structure Attachment {F : Type} (D : Template F) where
  k : ℕ
  e : ℕ
  ℓ : ℕ
  decode : B ℓ → Pattern F D.scheme.d k e
  live : B ℓ → B k → Bool
  charge : B ℓ → B k → ℝ
  coreSpan : B D.scheme.e ↪ B e

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Common stage boundary while the border is retained -/

