import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Volumes
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Restore.Travel
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Restore.Answer
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.History.Reads
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.History.BoardPush
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.AppendAddress
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Boundary

/-! # Computing the restoration masks once per host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Neighborhood

abbrev Raw (m d : ℕ) := Format.pair (Rows m d) (.vec m (Group.Flags d))

variable {m d t : ℕ}

variable (F : Type)
variable [Field F]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Extracting a matched view from the masks and nearby letters -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable (A : Attachment D)
local notation "d" => D.scheme.d

abbrev Letters := Window.Walks 2 d (.addr A.ℓ)
abbrev Question := Format.pair .bit (.pair (Preview d) (Letters A))

namespace Data
variable {A}
variable {N r s u : ℕ}
variable {a b : Wire}
variable (X Y : Data A N r s u a b)
variable {v : X.G.V}
variable {w : Y.G.V}
variable {k : Cell D.scheme.h}

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-!
# Canonical numbering of restored neighbors

A neighbor is described by a parent channel, possibly stationary,
and the suffix in the other parent's hardware. Rank these pairs
inside the set of at most four actual neighbors.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing
open Coloring
open Finset
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable {A : Attachment D}
variable {N r s u : ℕ}
variable {a b : Wire}
variable (X Y : Data A N r s u a b)
local notation "W" => Tether.width N r s
local notation "Z" => Tether.Host Unit r s W

abbrev parent (v : X.e.Space) := (cells v).1
abbrev seatAt (v : X.e.Space) := (cells v).2
abbrev shell (v : X.e.Space) := X.e.adj v

theorem project_edge {v y : X.e.Space} (h : y ∈ X.shell v) :
    X.parent y ∈ insert (X.parent v) (X.G.N (X.parent v)) :=
  project X.q.chart X.G.ns X.e.degree X.G.sub h

abbrev Key (d t : ℕ) := Option (B d) × B t

def key (v y : X.e.Space) : Key D.scheme.d (bits r s W) :=
  (X.q.chart.label (X.parent v) (X.parent y), suffix r s W (X.seatAt y))

def keys (v : X.e.Space) : ↥(X.shell v) ↪ Key D.scheme.d (bits r s W) where
  toFun y := X.key v y
  inj' y z he := by
    obtain ⟨hh, hr⟩ := Prod.mk.inj he
    have eq := X.q.chart.inj _ (X.project_edge y.property) (X.project_edge z.property) hh
    exact Subtype.ext (cells.injective (Prod.ext eq ((suffix ..).injective hr)))

def rank (v : X.e.Space) : ↥(X.shell v) ↪ B 3 :=
  History.Reset.rank (X.keys v) (by
    rw [Fintype.card_coe]; exact (Tether.adj_degree X.e.sw X.G.C X.core v).trans (by decide : 4 ≤ 2 ^ 3))

variable {X Y}
variable {v : X.e.Space}
variable {w : Y.e.Space}
variable (h : Agree X.q.core Y.q.core (X.parent v) (Y.parent w))
variable (eq : X.seatAt v = Y.seatAt w)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # Choosing a single response table for all restored records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable {A : Attachment D}
variable {N r s u : ℕ}
variable {a b : Wire}
variable (X Y : Data A N r s u a b)
local notation "W" => Tether.width N r s
local notation "L" => bits r s W
local notation "m" => D.scheme.m
local notation "Z" => Tether.Host Unit r s W

abbrev hostOut := Restore.host X.host r s W

def directory : Directory X.e.adj (m + L) :=
  Directory.numbered X.e.adj (Tether.adj_symm X.e.sw X.G.C X.G.cs) X.hostOut X.rank

abbrev frame := display X.q X.e X.loopless X.directory
abbrev pres := presents X.q X.e X.loopless X.directory
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # A short description of the new navigation rows -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable {A : Attachment D}
variable {N r s u : ℕ}
variable {a b : Wire}
variable (X Y : Data A N r s u a b)
local notation "W" => Tether.width N r s
local notation "L" => bits r s W
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # A single local lookup for the child header and the block record -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing
open Coloring
open scoped Classical

abbrev Hint (d l : ℕ) := Format.pair .bit (.pair .bit (.pair (.addr d) (.addr l)))
abbrev Output (ℓ d l : ℕ) := Format.pair (.addr ℓ) (.pair .bit (.vec 3 (Hint d l)))

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable (A : Attachment D)
variable (N r s : ℕ)
local notation "W" => Tether.width N r s
local notation "L" => bits r s W
local notation "m" => D.scheme.m
local notation "h" => D.scheme.h
local notation "d" => D.scheme.d

abbrev Query := Format.pair (.addr h) (.pair (.addr L) (Question A))
abbrev Reply := Output (script A.scheme).width d L
abbrev Replies := Format.vec (m + L) (.vec h (Reply A N r s))

namespace Data
variable {A N r s}
variable {u : ℕ}
variable {a b : Wire}
variable (X Y : Data A N r s u a b)

end Data

variable {A N r s}
variable {u : ℕ}
variable {a b : Wire}
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Gathering short labels for the restoration dictionary -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable (A : Attachment D)
variable (N r s : ℕ)
local notation "W" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "h" => D.scheme.h

abbrev Queries := Format.vec (m + W) (.vec h (Query A N r s))
abbrev ReadyQueries := Format.pair (Neighborhood.Rows m d) (Queries A N r s)
abbrev Source := Format.pair (.vec m .bit) (.pair (Raw m d) A.scheme.format)
abbrev Gathered := Format.pair (.vec m .bit) (.pair (.vec m (Preview d)) (Fmt.groups m d h (Letters A)))

def queryCost (v z : ℕ) :=
  4 * (A.format.width + 2 * (Source A).width)+
    (4 * (Format.vec m .bit).width + (4 * (2 ^ m * (100 + (m + 2 ^ radius d)) ^ 60) + 3 * Window.readCost m d v z))+
    4 * ((Gathered A).width + 34 * (ReadyQueries A N r s).width)

variable {A N r s}
variable {u w v z : ℕ}
variable {a b : Wire}
variable {P : Set (Table F)}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Reconstructing long addresses from bounded selectors -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing
open Finset
open scoped Classical

variable {F : Type}
variable [Field F]

variable {D : Template F}
variable (A : Attachment D)
variable (N r s : ℕ)
local notation "L" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "h" => D.scheme.h

abbrev RawReply := Format.pair (Neighborhood.Rows m d) (Replies A N r s)
abbrev result (u : ℕ) := template A.scheme (m + L) h u
def readsBound (_ : Attachment D) (N r s : ℕ) := 2 ^ d + (Hint d (bits r s (Tether.width N r s))).width

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Cost of writing a restored board from the attachment format -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable (A : Attachment D)
variable (N r s : ℕ)
local notation "B'" => bits r s (Tether.width N r s)
local notation "m" => D.scheme.m
local notation "d" => D.scheme.d
local notation "h" => D.scheme.h

def cost (u v z : ℕ) :=
  queryCost A N r s v z +
    (4 * (Neighborhood.Rows m d).width + 2 ^ (m + B') * (2 ^ h * (1 + (Query A N r s).width + (Reply A N r s).width))) +
    4 * ((RawReply A N r s).width + Install.localCost (readsBound A N r s) * (result A N r s u).format.width)

variable {A N r s}
variable {u : ℕ}
variable {a b : Wire}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-!
# Locating each exposed span after restoration

The suffix is determined by the old letter and the station index.
Every bit keeps its offset in the assigned span.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Packing
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable (A : Attachment D)
variable (N r s u : ℕ)
local notation "W" => Tether.width N r s

namespace Data
variable {A N r s u}
variable {a b : Wire}
variable (X : Data A N r s u a b)

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end
