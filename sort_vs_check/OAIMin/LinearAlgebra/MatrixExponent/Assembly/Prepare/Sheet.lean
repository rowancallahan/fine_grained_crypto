import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Restore.Spans
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Prepare.Parcel
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Group.ChildPaths

/-! # Grouping a board using only the transmitted loads -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
open Coloring
open Packing
open Rounds
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {D : Template F}
variable {r : D.format.obj}
variable {P : Rounds.Board F x y D.scheme.h}
variable (p : D.Presents r P)
variable {g H T a : ℕ}
variable {L θ : ℝ}
variable (ha : a < D.scheme.h)

local notation "n" => D.scheme.h - a
local notation "cost" => ((H : ℝ) * T / 2)

structure Plan (g H T : ℕ) where
  group : P.Plan a ha.le g H T
  tag : ∀ v i, D.intervals a ha.le 1 ((H : ℝ) * T / 2) g g r (Group.embed p.host a v) (cellIndex n i) =
    intervalCode n (group.here v i).2

namespace Plan
variable {p ha}
variable (G : p.Plan ha g H T)

def occurrence (i : P.diagram.V) := splitAddr P.V a ha.le (P.place i)
local notation "suffixOf" => (row (P := P) (ha := ha))

variable (hg : 0 < g)
variable (hH : 0 < H)
variable (hT : 0 < T)
variable (ok : P.Ready g H T L θ)
variable (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))

abbrev cells := P.withCells hg hH hT ha ok hs G.group
variable {R : ℕ}
variable (hd : (4 * g) ^ 300 < H)
variable (hR : 0 < R)
variable (hRT : R * H ^ 2 ≤ T)
variable (hx : ((wd x + wd y : ℕ) : ℝ) * H ≤ L)

end Plan
end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents
end

/-! # Suffix rows as read from the grouping controller -/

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
variable {g H T a : ℕ}
variable {L θ : ℝ}
variable {ha : a < D.scheme.h}
variable (G : p.Plan ha g H T)

local notation "n" => D.scheme.h - a
local notation "suffixOf" => (row (P := P) (ha := ha))
local notation "Col" => G.group.Colony

def labels (v : B D.scheme.m) (i : B a) :=
  D.intervals a ha.le 1 ((H : ℝ) * T / 2) g g r ((Match.rowIndex _ _).symm (v, i))

def active {q : ℕ} (f : B q → ℝ) := univ.filter (fun j => 0 < f j)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
end

/-! # Merging on a loopless board preserves the full kernel -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
open Coloring
open Packing
open Rounds
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {D : Template F}
variable {r : D.format.obj}
variable {P : Rounds.Board F x y D.scheme.h}
variable {p : D.Presents r P}
variable {g H T a R : ℕ}
variable {L θ : ℝ}
variable {ha : a < D.scheme.h}
variable (G : p.Plan ha g H T)
variable (hg : 0 < g)
variable (hH : 0 < H)
variable (hT : 0 < T)
variable (ok : P.Ready g H T L θ)
variable (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))
variable (hn : ∀ i, P.diagram.source i ≠ P.diagram.target i)

local notation "C" => G.cells hg hH hT ok hs
local notation "f" => G.bin hg hH hT ok hs
local notation "A" => Cells.before P

variable (hd : (4 * g) ^ 300 < H)
variable (hR : 0 < R)
variable (hRT : R * H ^ 2 ≤ T)
variable (hx : ((wd x + wd y : ℕ) : ℝ) * H ≤ L)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template.Presents.Plan
end

/-!
# Tracking an exterior bit through its equality station

Each old bit keeps its original station. For a boundary bit there
are two more ends, on opposite sides of the attached identity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
open Packing
open Rounds
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable (G : Diagram F x y)
local notation "E" => (Border.attach (ident F x y) G)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
end

/-! # Local labels and peer addresses of active rows -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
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
variable (C : Cells P a g H T L)
variable {S : Scheme F}
variable {r : S.format.obj}
variable (p : S.Presentation r P.diagram)
variable {m d k u : ℕ}
variable (bin : P.diagram.V → Fin H)
variable (w : (Frame S m d a k u).obj)

local notation "N" => scheme S m d a k u
local notation "out" => encode S w

abbrev rowAt (w : (Frame S m d a k u).obj) (t : B m × B a) := (w t.1).2 t.2

/-- Agreement of the transmitted rows with the original incidence
data, expressed entirely in short addresses. -/
structure Manifest where
  cell : C.A ↪ B m × B a
  number : Option (Fin H) ↪ B k
  zero : number none = 0
  rank : P.diagram.V → B u
  one : ∀ i j, 0 < P.diagram.arity i → 0 < P.diagram.arity j → C.cell i = C.cell j → rank i = rank j → i = j
  first : ∀ i, (p.vertex i).2.2 = 0
  slot_eq : ∀ i, 0 < P.diagram.arity i → slot S (rowAt w (cell (C.cell i))) (rank i) = number (some (bin i))
  pattern_eq : ∀ i, 0 < P.diagram.arity i →
    label S (rowAt w (cell (C.cell i))) (rank i) = S.pattern r (p.vertex i)
  appears : ∀ t j, slot S (rowAt w t) j ≠ 0 → ∃ i, 0 < P.diagram.arity i ∧ cell (C.cell i) = t ∧ rank i = j
  index : B m → B m → B d
  stay : ∀ v, index v v = 0
  self : ∀ v, (w v).1 0 = v
  peer : ∀ i s j t, 0 < S.width r (p.vertex i, s) → S.peer r (p.vertex i, s) = some (p.vertex j, t) →
    let v := cell (C.cell i)
    let v' := cell (C.cell j)
    ((rowAt w v (rank i)).2.2 s = (index v.1 v'.1, number (some (bin j)), rank j)) ∧
      (w v.1).1 (index v.1 v'.1) = v'.1 ∧ v.2 = v'.2

namespace Manifest
variable {C p bin w}
variable (A : Manifest C p bin w)

abbrev address (v : P.diagram.V) := A.cell (C.cell v)
abbrev mobile (v : P.diagram.V) := A.number (some (bin v))

theorem mobile_ne (v : P.diagram.V) : A.mobile v ≠ 0 :=
  fun h => Option.some_ne_none _ (A.number.injective (h.trans A.zero.symm))

abbrev idSlot (f : Option Bool) (v : P.diagram.V) := f.elim (A.mobile v) (fun _ => 0)
def place (f : Option Bool) (v : P.diagram.V) : (N).Vtx := ((A.address v).1, (A.address v).2, A.idSlot f v)
def span (f : Option Bool) (v : P.diagram.V) (s : B S.e) : (N).Span :=
  (A.place f v, Parcel.index _ _ (f.getD false, A.rank v, s))

theorem span_inj {v v' : P.diagram.V} {s s' : B S.e} {f f' : Option Bool}
    (hv : 0 < P.diagram.arity v) (hv' : 0 < P.diagram.arity v')
    (he : A.span f v s = A.span f' v' s') : f = f' ∧ v = v' ∧ s = s' := by
  have hl : A.address v = A.address v' := congrArg (fun t : (N).Span => (t.1.1, t.1.2.1)) he
  have ht : A.idSlot f v = A.idSlot f' v' := congrArg (fun t : (N).Span => t.1.2.2) he
  obtain ⟨hb, hr⟩ := Prod.mk.inj ((Parcel.index u S.e).injective (congrArg Prod.snd he))
  have hvv := A.one _ _ hv hv' (A.cell.injective hl) (Prod.mk.inj hr).1
  refine ⟨?_, hvv, (Prod.mk.inj hr).2⟩
  cases f <;> cases f'
  · rfl
  · exact ((A.mobile_ne v) ht).elim
  · exact ((A.mobile_ne v') ht.symm).elim
  · exact congrArg some hb

end Manifest
end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
end

/-! # The address of each physical wire end after merging -/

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

variable (sep : (Cells.before P).Separated (C.seat bin))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

/-! # Linking spans at a merged station -/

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

variable {i j : P.diagram.V}
variable {s t : B S.e}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

/-! # Peer alignment in the merged network -/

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

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel.Manifest
end

/-!
# Enumerating active rows in one colony

The temporary sheet contains the label, counter and elected interval
of every suffix. The record sent to the next stage keeps only active
rows and replaces remote host names by indices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Coloring
open Packing
open Rounds
open scoped Classical

variable {F : Type}
variable (D : Template F)
variable (n : ℕ)

abbrev Sheet := Format.vec n (.pair (.addr D.scheme.ℓ) (.pair (.addr D.count) (.addr (n + 1))))

namespace Sheet

variable {n}
variable (c : (D.Sheet n).obj)

def weights (j : B n) (i : B n) := if (c i).2.2 = (c j).2.2 then D.load (c i).2.1 else 0

def list (u : ℕ) (l : B n → ℝ) (i : B n) : B u :=
  let s := Presents.Plan.active l
  if h : i ∈ s ∧ s.card ≤ 2 ^ u then Fin.castLE h.2 (s.equivFin ⟨i, h.1⟩) else 0

abbrev rank (u : ℕ) (j : B n) := list u (weights D c j) j
abbrev bins (H T : ℕ) (hH : 0 < H) (j : B n) := Cells.chooseBin H T hH (weights D c j) j
abbrev slots (H : ℕ) := Nat.clog 2 (H + 1)

def number (H : ℕ) : Option (Fin H) ↪ B (slots H) :=
  ((finSuccEquiv H).symm.toEmbedding).trans (Fin.castLEEmb (Nat.le_pow_clog (by decide) _))

def live (j : B n) := Nonempty ((D.scheme.decode (c j).1).Pin 0)

def eligible (u : ℕ) (z : B (n + 1)) (b : B u) (j : B n) : Prop :=
  live D c j ∧ (c j).2.2 = z ∧ rank D c u j = b

def find (u : ℕ) (z : B (n + 1)) (b : B u) : Option (B n) :=
  if h : ∃ j, eligible D c u z b j then some h.choose else none

variable (H T : ℕ)
variable (hH : 0 < H)
variable (u d : ℕ)
variable (neigh : B D.scheme.d → (D.Sheet n).obj)
variable (nav : B (n + 1) → B D.scheme.d → B (n + 1) → B d)

def target (j : B n) (s : B D.scheme.e) : (Parcel.destination d (slots H) u).obj :=
  match (D.scheme.decode (c j).1).peer 0 s with
  | none => (0, 0, 0)
  | some t =>
    let w := neigh t.1
    (nav (c j).2.2 t.1 (w j).2.2, number H (some (bins D w H T hH j)), rank D w u j)

def record (z : B (n + 1)) : (Parcel.record D.scheme d (slots H) u).obj := fun i =>
  match find D c u z i with
  | none => (0, 0, fun _ => (0, 0, 0))
  | some j => (number H (some (bins D c H T hH j)), (c j).1, target D c H T hH u d neigh nav j)

end Sheet

variable [Field F]
variable (a : ℕ)
variable (ha : a < D.scheme.h)
variable (g H T : ℕ)
variable (r : D.format.obj)
local notation "q" => D.scheme.h - a

def sheet (v : B D.scheme.m) (x : B a) : (D.Sheet q).obj := fun j =>
  let i := D.position a ha.le x j
  ((r.1 v).2 i, D.counter r v i, Presents.Plan.labels (D := D) (r := r) (ha := ha)
    (g := g) (H := H) (T := T) v x j)

abbrev childInput := Child.fromGroup (D.groups a ha.le r) false
abbrev binNav := Child.neighbors q g (D.childInput a ha r)
abbrev childM := D.scheme.m + ((D.scheme.h - a) + 1)
abbrev childD := Child.nextWidth (D.scheme.h - a) g D.scheme.d

def childFrame (hH : 0 < H) (u : ℕ) : (Parcel.Frame D.scheme (D.childM a) (D.childD a g) a (Sheet.slots H) u).obj :=
  let Z := D.binNav a ha g r
  let y := Match.rowIndex D.scheme.m (q + 1)
  let f := D.sheet a ha g H T r
  fun i => (Z i, fun j => Sheet.record D (f (y i).1 j) H T hH u _
    (fun s => f (D.nav r (y i).1 s) j)
    (fun l s l' => Child.index Z (y.symm ((y i).1, l)) (y.symm (D.nav r (y i).1 s, l')))
    (y i).2)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end
