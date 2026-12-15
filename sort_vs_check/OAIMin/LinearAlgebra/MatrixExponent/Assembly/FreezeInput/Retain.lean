import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Boundary
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.VectorSort
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Serial
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Attachment.Frame
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Hold
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Template.Sweep
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.RetagStore
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Prepare.Parcel

/-! # Certifying a directed presentation by checking individual bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Seating
open scoped Classical

variable {F : Type}
variable [Field F]
variable {S : Scheme F}
variable {r : S.format.obj}
variable {a b : Wire}
variable {G : Diagram F a b}
variable (p : S.Seating r G)

namespace Connected
variable {p}
variable (h : p.Connected)
include h

end Connected
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Seating
end

section
/-! # Comparing the two address lists at one host -/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Alias
open Coloring

abbrev Input (m d d' p : ℕ) : Format :=
  .pair (.vec p (.vec d (.addr m))) (.vec d' (.vec p (.addr m)))

abbrev Output (d d' p : ℕ) : Format :=
  .vec p (.vec d (.vec d' (.vec p .bit)))

def mask {m d d' p : ℕ} (x : (Input m d d' p).obj) : (Output d d' p).obj :=
  fun i j y t => decide (x.1 i j = x.2 y t)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Alias
end

/-! # Ordered reads from the short records of neighboring hosts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Reattaching the frozen tables in their original port order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Packing
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {S : Scheme F}
variable {r : S.format.obj}
variable {G : Diagram F x y}
variable (p : S.Presentation r G)
variable (Z : Freeze G)

local notation "J" => Z.border.attach Z.core

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

section
/-!
# Reading neighboring rows and comparing old host addresses

The comparison bits are computed once per host and reused in every row.
The width of an address therefore contributes independently of the row count.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Inspect
open Coloring

variable {F : Type}
variable [Field F]
variable {u v N m d m' d' p a : ℕ}
variable {A : Format}
variable {L : Set (Table F)}
variable {I : Type*}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Inspect
end

/-!
# Keeping a full presentation beside a frozen core

The status mask sends mobile vertices to lane zero and frozen
vertices to lane one. The bit order within each span is unchanged.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]

namespace Pattern
variable {d k e : ℕ}
variable (P : Pattern F d k e)
variable (mobile : Bool)
variable (peerMobile : B d → Bool)

end Pattern

namespace Template
variable (D : Template F)
variable (u : ℕ)
variable (scale : ℝ)

end Template
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Widths, peers and table values under the two-lane placement -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.FreezeInput
open Coloring
open scoped Classical
variable {F : Type}
variable [Field F]
variable (D : Template F)
variable (u : ℕ)
variable (scale : ℝ)
variable (r : D.format.obj)
local notation "S" => D.scheme
local notation "A" => D.border u scale
local notation "U" => Attachment.scheme (D.border u scale)
local notation "out" => Attachment.rows (D.border u scale) (D.enclose u scale r)

variable (h : D.scheme.k = 0)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.FreezeInput
end

/-!
# Computing both records at the input to a frozen round

Ask for the cut on the first copy and carry the status bits and
original labels on the second. Serializing a short label only
reindexes its positions.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open scoped Classical
variable {F : Type}
variable [Field F]
variable (D : Template F)

variable (u : ℕ)
variable (scale : ℝ)

local notation "m" => D.scheme.m
local notation "p" => (2 ^ D.scheme.d)
local notation "ℓ" => D.scheme.ℓ
local notation "h" => D.scheme.h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

/-! # Presenting the attached diagram on two station lanes -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.FreezeInput
open Coloring
open scoped Classical
variable {F : Type}
variable [Field F]
variable (D : Template F)
variable (u : ℕ)
variable (scale : ℝ)
variable (r : D.format.obj)
local notation "S" => D.scheme
local notation "A" => D.border u scale
local notation "U" => Attachment.scheme (D.border u scale)
local notation "out" => Attachment.rows (D.border u scale) (D.enclose u scale r)
variable (h : D.scheme.k = 0)
variable {x y : Wire}
variable {G : Diagram F x y}
variable (p : D.scheme.Presentation r.1 G)

local notation "toLane" => dest D u scale r
local notation "toSpan" => newSpan D u scale r

local notation "q" => seat D u scale r h p

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.FreezeInput
end

/-!
# The two presentations of a concentrated term

The mobile part retains the order of each unit packet. The full
presentation restores the frozen tables and their tethers.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
open Coloring
open Packing
open Rounds
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {u : ℕ}
variable {D : Template F}
variable {r : D.format.obj}
variable {Q : LocalTerm F x y D.scheme.h u}
variable (s : D.Shows r Q)
variable (h : D.scheme.k = 0)
variable (hu : 0 < u)
variable (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)
variable (hL : L.tensor = Q.freeze.border.tensor)
variable (hc : L.charge = fun i => Q.charge i.val)
local notation "G" => Q.frame.hostOf hu L hL s.packets
local notation "A" => D.border u L.scale
local notation "rows" => D.enclose u L.scale r
local notation "old" => Scheme.Presentation.original Q.freeze

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
end

/-! # The retained exterior payload needs no further permutation -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
open Coloring
open Packing
open Rounds

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {u : ℕ}
variable {D : Template F}
variable {r : D.format.obj}
variable {Q : LocalTerm F x y D.scheme.h u}
variable (s : D.Shows r Q)
variable (h : D.scheme.k = 0)
variable (L : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Shows
end
