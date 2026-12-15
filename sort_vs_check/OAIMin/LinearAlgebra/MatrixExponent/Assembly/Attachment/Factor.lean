import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Attachment.Frame
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Boundary
import OAIMin.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Hop
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.History.FaceNames

/-! # Pulling a scalar factor through the attached border -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Border

variable {F T : Type}
variable [Field F]
variable [Fintype T]
variable {a b x y : Wire}
variable (Z : Border F T x y a b)
variable {G : Diagram F a b}
variable {S : Assembly.Scheme F}
variable {r : S.format.obj}

end OAI.LinearAlgebra.MatrixExponent.Packing.Border
end

/-!
# Addresses of the frozen stations after a change of host

The parent host is shared by all blocks of a child. Within a block,
a short pair of indices suffices to recover the old table and pins.
Unused candidates and the core station require no frozen record.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing
open Coloring
open scoped Classical

variable {F T : Type}
variable {D : Template F}
variable (A : Attachment D)
variable (Y : Template F)
variable (k : ℕ)

abbrev Place (Y : Template F) (k : ℕ) := B Y.scheme.m × B Y.scheme.h × B k

abbrev pointer := Format.pair .bit (.pair (.addr D.scheme.h) (.addr A.k))

def tag : Option (B D.scheme.h × B A.k) → A.pointer.obj
  | none => (false, 0, 0)
  | some t => (true, t)

structure Relocation where
  parent : B Y.scheme.m → B D.scheme.m
  prev : B Y.scheme.m → B Y.scheme.h → B k → Option (B D.scheme.h × B A.k)

namespace Relocation
variable {A Y k}
variable (R : A.Relocation Y k)

def back (j : Place Y k) : Option A.scheme.Vtx :=
  (R.prev j.1 j.2.1 j.2.2).map (Prod.mk (R.parent j.1))

def kept (r : A.format.obj) (j : Place Y k) :=
  (R.back j).filter (fun u => A.live (r.2 u.1 u.2.1) u.2.2 && decide (u.2.2 ≠ 0))

variable [Field F]
variable [Fintype T]
variable {x y a b : Wire}
variable {u v : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L D.scheme.h u}
variable {H : HostNet F L Y.scheme.h v}
variable {Z : Border F T a b x y}
variable {r : A.format.obj}
variable {s : Y.format.obj}
variable (q : A.Encloses r G Z)
variable (p : Y.Encodes s H)
variable (slot : T → B k)

structure Moves : Prop where
  positive : ∀ t, slot t ≠ 0
  iff : ∀ j t, R.back j = some (q.pres.vertex (.inr t)) ↔
    j = (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t)

theorem active (j : Place Y k) (w : A.scheme.Vtx) (h : R.kept r j = some w) :
    ∃ t, w = q.pres.vertex (.inr t) := by
  simp only [kept, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨t|t, ht⟩ := (q.occupied w).mp h.2.1
  · exact (h.2.2 (by rw [← ht, q.internal])).elim
  · exact ⟨t, ht.symm⟩

theorem kept_iff (h : R.Moves q p slot) (j : Place Y k) (t : T) :
    R.kept r j = some (q.pres.vertex (.inr t)) ↔
      j = (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t) := by
  have he := (q.occupied _).mpr ⟨.inr t, rfl⟩
  have hn : (q.pres.vertex (.inr t)).2.2 ≠ 0 := by rw [q.frozen]; exact q.positive t
  simp only [kept, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq, he, true_and, h.iff]
  exact and_iff_left hn

end Relocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Bounding the number of live frozen stations at one occurrence -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment

open Coloring
open Packing
open Finset
open scoped Classical

def occupiedSeats {k : ℕ} (live : B k → Bool) : Finset (B k) :=
  univ.filter fun j => j ≠ 0 ∧ live j = true

variable {F T : Type}
variable [Field F]
variable [Fintype T]
variable {x y a b : Wire}
variable {D : Template F}
variable {A : Attachment D}
variable {r : A.format.obj}
variable {u N : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L D.scheme.h u}
variable {Z : Border F T a b x y}
variable {δ : ℝ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Relabeling attachment records without changing any port order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment

open Coloring
open Packing

variable {F T : Type}
variable {D : Template F}
variable (A : Attachment D)
variable (n : ℕ)
variable (read : B n → B A.ℓ)

variable [Field F]
variable [Fintype T]
variable {x y a b : Wire}
variable {u : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L D.scheme.h u}
variable {Z : Border F T a b x y}
variable {A n read}
variable {core : D.format.obj}
variable {old : A.label.obj}
variable {fresh : (A.recode n read).label.obj}

variable (q : A.Encloses (core, old) G Z)
variable (h : old = fun i j => read (fresh i j))

variable {width height : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Enlarging a station's span index without changing its bits or value -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open scoped Classical

structure Station (F : Type) (e : ℕ) where
  width : B e → ℕ
  value : ((Σ j, Fin (width j)) → Bool) → F

namespace Station
variable {F : Type}
variable {d k e f : ℕ}

def ofPattern (p : Pattern F d k e) (t : B k) : Station F e :=
  ⟨p.width t, fun x => p.value t (fun s i => x ⟨s, i⟩)⟩

def blank [One F] : Station F e := ⟨fun _ => 0, fun _ => 1⟩

abbrev Pins (s : Station F e) := Σ j, Fin (s.width j)

variable (s : Station F e)
variable (index : B e ↪ B f)

private def size := Function.extend index s.width (fun _ => 0)

private theorem size_at (i : B e) : s.size index (index i) = s.width i :=
  index.injective.extend_apply _ _ _

private def embed : s.Pins ≃ (Σ j, Fin (s.size index j)) := by
  let g : s.Pins ↪ (Σ j, Fin (s.size index j)) :=
    Function.Embedding.sigmaMap index (fun i => (finCongr (s.size_at index i).symm).toEmbedding)
  refine Equiv.ofBijective g ⟨g.injective, ?_⟩
  rintro ⟨j, i⟩
  by_cases h : j ∈ Set.range index
  · obtain ⟨t, rfl⟩ := h
    exact ⟨⟨t, i.cast (s.size_at index t)⟩, rfl⟩
  · have hz : s.size index j = 0 := Function.extend_apply' _ _ _ h
    exact Fin.elim0 (i.cast hz)

def enlarge : Station F f := ⟨s.size index, fun x => s.value (x ∘ s.embed index)⟩

variable {s index}
variable {t : Station F f}
variable (h : t = s.enlarge index)

end Station
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-!
# The label of a reattached occurrence

One core table is selected per occurrence. Each frozen station keeps
its old table selector and station number. New peer indices refer to
a common neighbor list and carry no global host names.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open Packing
open scoped Classical

variable {F : Type}
variable {D : Template F}
variable (A : Attachment D)
variable (Y : Template F)
variable (k : ℕ)

abbrev spanBits := max A.e Y.scheme.e
def inner : B Y.scheme.e ↪ B (A.spanBits Y) := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (le_max_right ..))
def outer : B A.e ↪ B (A.spanBits Y) := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (le_max_left ..))

abbrev member := Format.pair .bit (.pair (.addr A.ℓ) (.addr A.k))
abbrev endpoint := Format.pair (.addr Y.scheme.d) (.pair (.addr k) (.addr (A.spanBits Y)))
abbrev contact := Format.pair .bit (.pair .bit (A.endpoint Y k))
abbrev record := Format.pair (.addr Y.scheme.ℓ) (.vec k (A.member.pair (.vec (A.spanBits Y) (A.contact Y k))))

variable [Field F]

def station (r : (A.record Y k).obj) (j : B k) : Station F (A.spanBits Y) :=
  let t := (r.2 j).1
  if t.1 then
    if j = 0 then (Station.ofPattern (Y.scheme.decode r.1) 0).enlarge (A.inner Y)
    else (Station.ofPattern (A.decode t.2.1) t.2.2).enlarge (A.outer Y)
  else Station.blank

def pattern (r : (A.record Y k).obj) : Pattern F Y.scheme.d k (A.spanBits Y) where
  width j := (A.station Y k r j).width
  direction j l := ((r.2 j).2 l).1
  peer j l :=
    let p := (r.2 j).2 l
    if p.2.1 ∧ 0 < (A.station Y k r j).width l then some p.2.2 else none
  value j x := (A.station Y k r j).value (fun p => x p.1 p.2)

abbrev transport : Attachment Y where
  k := k
  e := A.spanBits Y
  ℓ := (A.record Y k).width
  decode := A.pattern Y k ∘ (A.record Y k).serial.symm
  live i j := (((A.record Y k).serial.symm i).2 j).1.1
  charge i j :=
    let t := (((A.record Y k).serial.symm i).2 j).1
    if j ≠ 0 ∧ t.1 then A.charge t.2.1 t.2.2 else 0
  coreSpan := A.inner Y

namespace Relocation
variable {A Y k}
variable (R : A.Relocation Y k)
variable (r : A.format.obj)
variable (s : Y.format.obj)
variable (active : B Y.scheme.m → B Y.scheme.h → Bool)
variable (links : A.Links Y k)

local notation "U" => A.transport Y k
local notation "w" => R.write r s active links
local notation "out" => rows U w

end Relocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-!
# Finding the new peer of a tether

A core exterior span points to its previous core span. A frozen
span points to its previous station and keeps its span number.
Compare these names to the old peer name over the new neighbor list.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open Packing
open BatchDescent
open scoped Classical

variable {F : Type}
variable {D Y : Template F}
variable (A : Attachment D)
variable {k m : ℕ}

def fromCore (j : D.scheme.Span) : A.scheme.Span :=
  ((j.1.1, j.1.2.1, 0), A.coreSpan j.2)

namespace Relocation
variable [Field F]
variable {A}
variable (R : A.Relocation Y k)
variable (r : A.format.obj)
variable (s : Y.format.obj)
variable (M : Trail.Move D.scheme Y.scheme m)

local notation "U" => A.transport Y k
local notation "Sp" => Scheme.Span (scheme U)

def previous (j : Sp) : Option A.scheme.Span :=
  if j.1.2.2 = 0 then
    Function.extend (A.inner Y) (fun t => (M.previous ((j.1.1, j.1.2.1, 0), t)).map A.fromCore)
      (fun _ => none) j.2
  else Function.extend (A.outer Y) (fun t => (R.kept r j.1).map (fun z => (z, t))) (fun _ => none) j.2

theorem previous_core (j : Y.scheme.Span) (h : j.1.2.2 = 0) :
    R.previous r M ((U).fromCore j) = (M.previous j).map A.fromCore := by
  rcases j with ⟨⟨x, y, z⟩, t⟩
  change z = 0 at h
  subst z
  simp only [previous, fromCore, ↓reduceIte, transport, (A.inner Y).injective.extend_apply]

end Relocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Occupied station slots in a moved attachment -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation
open Coloring
open Packing
open scoped Classical

variable {F T : Type}
variable [Field F]
variable [Fintype T]
variable {D Y : Template F}
variable {A : Attachment D}
variable {k : ℕ}
variable {x y a b : Wire}
variable {u v : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L D.scheme.h u}
variable {H : HostNet F L Y.scheme.h v}
variable {Z : Border F T a b x y}
variable {r : A.format.obj}
variable {s : Y.format.obj}
variable {R : A.Relocation Y k}
variable {q : A.Encloses r G Z}
variable (p : Y.Encodes s H)
variable (slot : T → B k)

def frozen (t : T) : Place Y k := (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t)

namespace Moves
variable {p slot}
variable (h : R.Moves q p slot)

variable {live : B Y.scheme.m → B Y.scheme.h → Bool}
variable (ok : WriteActive p live)
variable (links : A.Links Y k)

end Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation
end

/-!
# Short queries for the old attachment records

Each new core span and each candidate frozen station reads at most
one old label. A host index on a query refers to a shared list of
sources, including the parent itself.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open Packing
open BatchDescent
open scoped Classical

variable {F : Type}
variable {D Y : Template F}
variable (A : Attachment D)
variable (Y : Template F)
variable (k p : ℕ)

variable {Y k p}

variable {A}

namespace Query
variable (q : Query A Y k p)
variable (self : B p)
variable (i : B Y.scheme.m)
variable (j : B Y.scheme.h)

end Query
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Pin bijections for the retained border and the new core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open Packing
open scoped Classical

namespace Relocation.Moves
variable {F T : Type}
variable [Field F]
variable [Fintype T]
variable {D Y : Template F}
variable {A : Attachment D}
variable {k : ℕ}
variable {x y a b : Wire}
variable {u v : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L D.scheme.h u}
variable {H : HostNet F L Y.scheme.h v}
variable {Z : Border F T a b x y}
variable {r : A.format.obj}
variable {s : Y.format.obj}
variable {R : A.Relocation Y k}
variable {q : A.Encloses r G Z}
variable {p : Y.Encodes s H}
variable {slot : T → B k}
variable (h : R.Moves q p slot)
variable {live : B Y.scheme.m → B Y.scheme.h → Bool}
variable (ok : WriteActive p live)
variable (links : A.Links Y k)

local notation "W" => scheme (A.transport Y k)
local notation "out" => rows (A.transport Y k) (R.write r s live links)

end Relocation.Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Following the ordered bits from both sides of an attachment -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Coloring
open Packing
open scoped Classical

variable {F T : Type}
variable [Fintype T]
variable {x y a b : Wire}

namespace Packing.Border
variable (Z : Border F T a b x y)
variable (G : Diagram F x y)

end Packing.Border

namespace Assembly.Attachment
variable [Field F]
variable {D Y : Template F}
variable {A : Attachment D}
variable {k : ℕ}
variable {u v : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L D.scheme.h u}
variable {H : HostNet F L Y.scheme.h v}
variable {Z : Border F T a b x y}
variable {r : A.format.obj}
variable {s : Y.format.obj}
variable {R : A.Relocation Y k}
variable (q : A.Encloses r G Z)
variable {p : Y.Encodes s H}
variable {slot : T → B k}

namespace Relocation.Moves
variable {q}
variable (h : R.Moves q p slot)
variable {live : B Y.scheme.m → B Y.scheme.h → Bool}
variable (ok : WriteActive p live)
variable (links : A.Links Y k)

end Relocation.Moves
end Assembly.Attachment
end OAI.LinearAlgebra.MatrixExponent
end
