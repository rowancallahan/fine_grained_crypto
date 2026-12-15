import OAIMin.LinearAlgebra.MatrixExponent.Rounds.Contraction.Access
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Volumes
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Template.Sweep
import OAIMin.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.History.Reads
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Extension
import OAIMin.LinearAlgebra.MatrixExponent.Shaving.Defs
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Beat

/-! # The dyadic banks and their child channels fit the sorting range -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Assembly
variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {T : Template F}
variable {A : Attachment T}
variable {L : BorderLimit F x y}
variable {P : Bound}
variable {p : Prices F}
variable {r b u v z payload d B K H : ℕ}
variable {σ : ℝ}

private theorem bank_size (m n h w : ℕ) (hm : 2 * n + h + 4 ≤ m) (hw : 2 * m ≤ w) :
    2 ^ (n + 1) * ((h + 1) * (2 ^ m + 2 ^ (m + (n + 1)))) < 2 ^ w := by
  have hx : 2 ^ m + 2 ^ (m + (n + 1)) ≤ 2 ^ (m + (n + 1) + 1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)) _
  calc
    _ ≤ 2 ^ (n + 1) * (2 ^ h * 2 ^ (m + (n + 1) + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self hx)
    _ = 2 ^ ((n + 1) + (h + (m + (n + 1) + 1))) := by rw [← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem fanout (h : Input A L P p r b u v z payload d B K H σ) :
    2 ^ (r + 1) * ((payload + 1) * (2 ^ T.scheme.m + 2 ^ (T.scheme.m + (r + 1)))) < 2 ^ p.w := by
  apply bank_size _ _ _ _ _ h.upper
  have hs : short A r z payload ≤ T.scheme.m :=
    (Nat.le_self_pow h.positive.ne' _).trans h.small
  have hj := h.group
  have ha := Nat.two_pow_pos A.k
  have hb := Nat.two_pow_pos A.e
  have hc := Nat.two_pow_pos T.scheme.e
  have hr : r < 2 ^ r := Nat.lt_two_pow_self
  unfold short base at hs
  omega

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

/-! # Common bounds on the widths and counters in both phases -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing
open Assembly
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {T : Template F}
variable {A : Attachment T}
variable {L : BorderLimit F x y}
variable {P : Bound}
variable {p : Prices F}
variable {r b u v z payload d B K H Δ C : ℕ}
variable {σ : ℝ}
variable (h : Input A L P p r b u v z payload d B K H σ)
variable (q : (frame A L u z payload Δ C P).state)

variable (g : ℕ)

variable {a z' : ℕ}
variable (G : HostNet F q.val.L a z')

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Parameters for uniform bounds during contractions with a fixed border -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly
open Packing
export BatchDescent.Phase (Poly)
namespace Poly
export MatrixExponent.BatchDescent.Phase.Poly (const of_le pow_sum)
end Poly

namespace Case
variable {k : Type}
variable [Field k]
variable {b d B : ℕ}
variable (i : Case k b d B)
local notation "I" => Case k b d B

variable {f : Case k b d B → ℕ}

end Case
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-!
# Charges on host addresses and short block records

Multiplication by a short quantity is allowed in both terms of the
budget. Multiplication by the world size is confined to the first.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
variable {κ : Type}
variable [Field κ]
variable {b d B : ℕ}
local notation "I" => Case κ b d B

variable {j f g n : Case κ b d B → ℕ}

namespace Mixed

end Mixed

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
end

/-! # Controlling widths after an expansion of hosts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
open Assembly
open Coloring
variable {κ : Type}
variable [Field κ]
variable {b d B : ℕ}
local notation "I" => Case κ b d B

namespace Child

variable {N : (i : Case κ b d B) → Template i.F}
variable {δ f : Case κ b d B → ℕ}
variable (H : Child N δ)
include H

variable {j v : Case κ b d B → ℕ}
variable (hj : Short (fun i => 2 ^ j i))
variable (hv : Row v)

include hj
include hv

end Child
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
end

/-! # Budgets for common headers and per-block fields -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
open Coloring
open Assembly

variable {κ : Type}
variable [Field κ]
variable {b d B : ℕ}
local notation "I" => Case κ b d B

namespace Width
variable {A E : Case κ b d B → Format}
variable {t f g : Case κ b d B → ℕ}

end Width

namespace Child
variable {N : (i : Case κ b d B) → Template i.F}
variable {δ : Case κ b d B → ℕ}
variable {A : Case κ b d B → Format}
variable (h : Child N δ)
include h

end Child
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
end

/-!
# Uniform sorting prices over extensions of the ground field

Choose the exponent of the width threshold before the extension
field is chosen. Mapping a permutation tensor to the extension
preserves its cost and all its zero-one entries.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
open Filter

variable {F : Type}
variable [Field F]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
end

/-! # The two elementary operations on an attached core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Interface to a fixed number of reductions on an attached core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction

open Assembly
variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {T Y : Template F}

variable (A : Attachment T)
variable (L : BorderLimit F x y)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

section
/-! # Growth of the control parameters in one contraction -/

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Growth
open Assembly

variable {F : Type}
variable {T Y : Template F}
variable {A : Attachment T}
variable {A' : Attachment Y}
variable {r z payload n K H : ℕ}
variable (g : Growth A A' r z payload n K H)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Growth
end

/-!
# Composing quantitative bounds for attached contractions

Growth of the host count is controlled by the number of block
coordinates consumed in the phase. For local work the bound stays
polynomial in the short records without the global address length.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Growth
open Assembly

variable {F : Type}
variable {x y : Wire}
variable {T Y Z : Template F}
variable {A : Attachment T}
variable {A' : Attachment Y}
variable {A'' : Attachment Z}
variable {r z payload n K H n' K' H' : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Growth
end
