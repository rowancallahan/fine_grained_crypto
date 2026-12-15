import OAIMin.LinearAlgebra.MatrixExponent.Assembly.ChannelPlan
import OAIMin.LinearAlgebra.MatrixExponent.Control.BucketNet
import OAIMin.LinearAlgebra.MatrixExponent.Install.Weight
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.VectorSort
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Hold
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.Add
import Mathlib.Algebra.Group.Fin.Basic
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Serial
import OAIMin.LinearAlgebra.MatrixExponent.Routing.Control.Keys
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Match.Reciprocal

/-! # Pinning the unused suffix of each payload slot -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload

open Coloring
open Transcript
open scoped Classical

variable {m V k : ℕ}
variable (p : Payload m V k)

variable {F : Type}
variable [Field F]
variable {u : ℕ}
variable {L : Set (Table F)}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload
end

section
/-! Circuit for gathering a packet from span metadata. -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
open Coloring
noncomputable section

variable (F : Type)
variable [Field F]
variable {j h k t : ℕ}

end
end OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
end

section
/-! Pointers from channel starts, span lengths and local bank addresses. -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
open Coloring
noncomputable section
variable {j h k t : ℕ}

variable (F : Type)
variable [Field F]

end
end OAI.LinearAlgebra.MatrixExponent.Assembly.Intervals
end

/-! A sparse edge list determines the global peer permutation. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

namespace Peers

variable {p q : ℕ}

end Peers

namespace Bank
variable {A D : Format}
variable {P : Bank A D}
variable {k d : ℕ}
variable (i : P.Level k d)

namespace Links
variable (L : P.Links k d)
variable (i : P.Level k d)

end Links
end Bank
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! Expand compact interval metadata only at the local channel endpoints. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Channels
open Coloring
open scoped Classical

variable {A D : Format}
variable (S : Channels A D)
variable (n : S.I → ℕ)

private abbrev Global := Format.pair (Fmt.pi (fun k => Perm (S.count k))) (Fmt.raw D.pins)

def pointerCost (j k : ℕ) := 4 * (2 ^ max j k * (100 + (max j k + 3 * k)) ^ 101)

def expandCost := (∑ i, pointerCost (n i) (S.localWidth i)) + 4 * S.Global.width

end OAI.LinearAlgebra.MatrixExponent.Assembly.Channels
end

/-!
# Encoding active gathers by disjoint runs

A run specifies its first position in the packed lane, length and
first bank address. No condition is needed on unused ports, whose
permutation is the identity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank

open Coloring
open scoped Classical

variable {A D : Format}
variable {P : Bank A D}
variable {k d : ℕ}

namespace Links
variable (M : P.Links k d)


end Links
end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end

/-! # Expanding a description by contiguous intervals -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
open Coloring
open scoped Classical

variable {A D : Format}
variable (P : Bank A D)
variable (k d : ℕ)
variable (n : P.Endpoint k d → ℕ)

variable {P k d}
variable (M : P.Links k d)
variable (x : (P.intervals k d n).obj)

namespace Links

end Links
end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end

/-!
# Changing the station number of the exterior

At a host, all exterior bits use a common station number. Changing
this number preserves their order by block, span and bit offset.
Thus the same physical payload can be used before and after the cut.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {S U : Scheme F}
variable {x : S.format.obj}
variable {y : U.format.obj}
variable {a b : Wire}
variable {G H : Diagram F a b}
variable (p : S.Presentation x G)
variable (q : U.Presentation y H)
variable {V k : ℕ}

namespace Retag
variable {p q}
variable (t : Retag p q)

end Retag
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-! # Uniqueness of the order-preserving enumeration in a payload bank -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

variable {m n V k : ℕ}
variable {I : Type}

namespace Scheme.Presentation.Retag
variable {F : Type}
variable [Field F]
variable {S U : Scheme F}
variable {x : S.format.obj}
variable {y : U.format.obj}
variable {a b : Wire}
variable {G H : Diagram F a b}
variable {p : S.Presentation x G}
variable {q : U.Presentation y H}
variable (t : Retag p q)

end Scheme.Presentation.Retag
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! Expand sparse peers as singleton intervals. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Peers

open Coloring
variable (F : Type)
variable [Field F]
variable {q t : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Peers
end

/-! Reading physical port addresses from fixed slot-and-lane lookup tables. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

namespace Peers
variable (F : Type)
variable [Field F]

end Peers

namespace Bank
variable {A D : Format}
variable (P : Bank A D)
variable {k d h q : ℕ}
variable (i : P.Level k d)
variable (host : P.Slot ↪ B h)
variable (hd : d ≤ 2 ^ q)

abbrev pairCode (h q : ℕ) := Format.pair (.addr h) (.addr q)

def codePort : P.Port d i.1.val ↪ (pairCode h q).obj where
  toFun e := (host e.1.val, e.2.castLE ((min_le_left _ _).trans hd))
  inj' := by
    rintro ⟨s, v⟩ ⟨t, w⟩ he
    have h : s = t := Subtype.ext (host.injective (congrArg Prod.fst he))
    subst t
    have h : v = w := Fin.ext (congrArg (fun x => x.2.val) he)
    rw [h]

end Bank
end OAI.LinearAlgebra.MatrixExponent.Assembly
end
