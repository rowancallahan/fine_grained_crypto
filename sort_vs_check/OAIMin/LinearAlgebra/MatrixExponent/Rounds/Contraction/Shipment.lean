import OAIMin.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat.Fanout
import OAIMin.LinearAlgebra.MatrixExponent.Rounds.Scale
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.SpanSupplies
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Volumes
import OAIMin.LinearAlgebra.MatrixExponent.Rounds.Contraction.Access
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Attachment.ShortNet
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Beat

/-! # Relaxing the degree and resource allowances after a contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction

open Assembly
variable {F k : Type}
variable [Field F]
variable [Field k]
variable {x y : Wire}
variable {T Y : Template F}
variable {A : Attachment T}
variable {A' : Attachment Y}
variable {L : BorderLimit F x y}
variable {r b u v z payload d B n e K K' H H' Δ Δ' Δ'' C C' : ℕ}
variable {ρ c ρ' c' σ : ℝ}
variable {P P' : Bound}
variable {p : Prices F}

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Physical costs of two consecutive blocks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Block

open Assembly
variable {F : Type}
variable {x y : Wire}
variable {T Y : Template F}
variable {A : Attachment T}
variable {A' : Attachment Y}
variable {L : BorderLimit F x y}
variable {r z payload n K J H : ℕ}
variable {ρ c τ b σ : ℝ}
variable {P : Bound}

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Block
end

/-! # Reserving wire histories within the frozen-charge bound -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing

namespace Contraction

variable {s : Plan}
variable {L : ℝ}

end Contraction

open scoped Classical

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

/-! # From a concentrated term to a restorable attached core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly
open Packing
open Finset

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {D : Template F}
variable (A : Attachment D)
variable (s : Plan)
variable (T : ℕ)
variable (L : ℝ)
variable (z payload : ℕ)

variable {A s T L z payload}

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-!
# Concentration bounds for a specified ordering of the core packets

The presentation fixes a packet order. Changing this order leaves the
initial charge, core width and parallel tether counts unchanged.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly
open Packing
open scoped Classical

variable {F : Type}
variable {x y : Wire}
variable {h u : ℕ}
variable {s : Plan}
variable (hs : s.Fits)
variable (L : ℝ)
variable (Q : LocalTerm F x y h u)

variable (hu : 0 < u)
variable (E : Packets Q.freeze.core u)

local notation "G" => hosted hs L Q hu E
local notation "old" => Q.host (s.two hs) hu

variable {L Q}
variable {R T g : ℕ}
variable {P : Rounds.Input F x y h s.D T R g (10000 * L)}
variable (hc : Concentrated P Q s.C s.d 10)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Admitting a posted term of the concentration expansion -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing
open Assembly
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {D : Template F}
variable {A : Attachment D}
variable {s : Plan}
variable {z : ℕ}
variable (hs : s.Fits)
variable (L : ℝ)
variable (Q : LocalTerm F x y D.scheme.h (s.b * z))
variable (hu : 0 < s.b * z)
variable (E : Packets Q.freeze.core (s.b * z))
variable {rows : A.format.obj}
variable (q : A.Encloses rows (hosted hs L Q hu E) Q.freeze.border)

variable {L Q hu E}
variable {T R g : ℕ}
variable {P : Rounds.Input F x y D.scheme.h s.D T R g (10000 * L)}
local notation "X" => incoming hs L Q hu E q

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Running the core contractions at the scale of a complete round -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly

variable {F k : Type}
variable [Field F]
variable [Field k]
variable {x y : Wire}
variable {D : Template F}

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-!
# The cost of a transfer using wide tagged permutation

Pad the control width past the sorting threshold. The bound on
the number of contacts pays for the dyadic payload transfer as well.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
open Assembly
open Coloring

variable {F : Type}
variable [Field F]
variable (W : Prices F)

def transferCost (m V k m' V' k' p : ℕ) :=
  let q := max k k'
  500000 * ((102 + q) ^ 8 + W.W) * (q + 1) ^ 2 * (1 + (V + V') + 2 ^ p * (2 ^ m + 2 ^ m') * (W.w ^ W.power + W.w + 1))

def shipment (size m V k m' V' k' p l n : ℕ) :=
  let v := (Payload.Script.item l p n).width + W.w ^ W.power
  4 * size + (Payload.Script.cost m k m' k' p l v (W.W * (2 ^ m * v)) (W.W * (2 ^ m' * v)) +
    Payload.Script.commandCost m V k m' V' k' (2 ^ p) p l n) +
    W.transferCost m V k m' V' k' p

variable {I : Type*}
variable {X Y : Format}
variable {x : I → X.obj}
variable {y : I → Y.obj}
variable {weight : I → F}
variable {u s : ℕ}
variable {L : Set (Table F)}
variable {m V k m' V' k' p l n : ℕ}
local notation "Ch" => PeerLayout.S m V k m' V' k' (2 ^ p)
local notation "Cmd" => Payload.Script m m' p l n

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
end

/-! # Compacting the frozen selectors after either elementary phase -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing
open Assembly
variable {F : Type}
variable [Field F]
variable {T Y : Template F}
variable {A : Attachment T}
variable {x y : Wire}
variable {L : BorderLimit F x y}
variable {k N u z payload Δ C : ℕ}
variable {P : Bound}

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # The available reserves and address space at the intermediate boundary -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly
open Block
variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {T Y : Template F}
variable {A : Attachment T}
variable {A' : Attachment Y}
variable {L : BorderLimit F x y}
variable {r b b' u v z payload d B n n' K J H G H' : ℕ}
variable {ρ c σ : ℝ}
variable {P : Bound}
variable {p : Prices F}

variable (h : Start A L P p r (b * b') u v z payload d B (n + n') (fee K ρ c * J) G σ)

include h

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-!
# Composing contractions with frozen vertices

Form the union of the two finite sets of labels. Since both
transformations use the same border and intermediate port order,
composition sums exactly over the intermediate records.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly
open scoped Classical

variable {F k : Type}
variable [Field F]
variable [Field k]
variable {x y : Wire}
variable {T : Template F}
variable {A : Attachment T}
variable {L : BorderLimit F x y}
variable {P : Bound}
variable {p : Prices F}
variable {r u v w z payload Δ Δ' Δ'' C C' C'' b b' n n' e e' K J H H' : ℕ}
variable {ρ c τ a σ : ℝ}

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

/-! # Repeated contraction and degree reset on an attached core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing

variable {k : Type}
variable [Field k]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end
