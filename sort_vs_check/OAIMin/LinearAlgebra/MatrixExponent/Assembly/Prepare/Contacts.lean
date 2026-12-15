import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Prepare.Sheet
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Prepare.Parcel

/-! # Recovering occupied rows and their ranks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
open Coloring
open Packing
open Rounds
open Finset
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {D : Template F}
variable {r : D.format.obj}
variable {P : Rounds.Board F x y D.scheme.h}
variable {p : D.Presents r P}
variable {g H T a u : ℕ}
variable {L θ : ℝ}
variable {ha : a < D.scheme.h}
variable (G : p.Plan ha g H T)

local notation "n" => D.scheme.h - a
local notation "old" => P.diagram
local notation "suffixOf" => (row (P := P) (ha := ha))
local notation "colony" => G.group.Colony
local notation "page" => D.sheet a ha g H T r

local notation "base" => (parent (p := p))
local notation "top" => (prefixOf (P := P) (ha := ha))
local notation "atSheet" => (sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))

variable (hg : 0 < g)
variable (hH : 0 < H)
variable (hT : 0 < T)
variable (ok : P.Ready g H T L θ)
variable (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))

abbrev depth (H : ℕ) (θ : ℝ) := Nat.clog 2 ⌈(H : ℝ) / θ⌉₊

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
end

/-! # Reading old and copied bits from the merged tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds
open Packing
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {h a g H T : ℕ}
variable {L : ℝ}
variable {P : Rounds.Board F x y h}
variable {C : Cells P a g H T L}
variable {S : Scheme F}
variable {r : S.format.obj}
variable {p : S.Presentation r P.diagram}
variable {m d k u : ℕ}
variable {bin : P.diagram.V → Fin H}
variable {w : (Frame S m d a k u).obj}
variable (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w

variable (t : (scheme S m d a k u).Pin (encode S w) → Bool)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

/-! # Evaluating all the rows of a group -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds
open Packing
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {h a g H T : ℕ}
variable {L : ℝ}
variable {P : Rounds.Board F x y h}
variable {C : Cells P a g H T L}
variable {S : Scheme F}
variable {r : S.format.obj}
variable {p : S.Presentation r P.diagram}
variable {m d k u : ℕ}
variable {bin : P.diagram.V → Fin H}
variable {w : (Frame S m d a k u).obj}
variable (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w
open Finset

variable (t : (scheme S m d a k u).Pin (encode S w) → Bool)
variable (hn : ∀ v, P.diagram.arity v = 0 → ∀ z, Transcript.sample (P.diagram.table v) z = 1)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

/-! # Presenting the merged diagram -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
open Rounds
open Packing
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {h a g H T : ℕ}
variable {L : ℝ}
variable {P : Rounds.Board F x y h}
variable {C : Cells P a g H T L}
variable {S : Scheme F}
variable {r : S.format.obj}
variable {p : S.Presentation r P.diagram}
variable {m d k u : ℕ}
variable {bin : P.diagram.V → Fin H}
variable {w : (Frame S m d a k u).obj}
variable (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w

open Finset

variable (sep : (Cells.before P).Separated (C.seat bin))
variable (hn : ∀ v, P.diagram.arity v = 0 → ∀ z, Transcript.sample (P.diagram.table v) z = 1)

variable (hd : p.Directed)

variable (R : ℕ)
end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

/-! # Resolving original contacts on the child host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
open Coloring
open Packing
open Rounds
open Finset
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {D : Template F}
variable {r : D.format.obj}
variable {P : Rounds.Board F x y D.scheme.h}
variable {p : D.Presents r P}
variable {g H T a u : ℕ}
variable {L θ : ℝ}
variable {ha : a < D.scheme.h}
variable (G : p.Plan ha g H T)

local notation "n" => D.scheme.h - a
local notation "old" => P.diagram
local notation "suffixOf" => (row (P := P) (ha := ha))
local notation "colony" => G.group.Colony
local notation "page" => D.sheet a ha g H T r
local notation "base" => (parent (p := p))
local notation "top" => (prefixOf (P := P) (ha := ha))
local notation "atSheet" => (sheetAt (p := p) (ha := ha) (g := g) (H := H) (T := T))

local notation "nav" => D.binNav a ha g r
local notation "host" => Child.host p.host n

variable (hH : 0 < H)
local notation "frame" => D.childFrame a ha g H T r hH u
local notation "back" => Equiv.symm (Match.rowIndex D.scheme.m (n + 1))

variable {i j : P.diagram.V}
variable {s t : B D.scheme.e}

variable (hg : 0 < g)
variable (hT : 0 < T)
variable (ok : P.Ready g H T L θ)
variable (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))
local notation "C" => G.cells hg hH hT ok hs
local notation "bin" => G.bin hg hH hT ok hs

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
end
