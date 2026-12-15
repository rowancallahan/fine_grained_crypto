import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Attachment.Frame
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Restore.Travel
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Shipment.Bound
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Compute

/-!
# Assigning canonical slots and outlets

An arbitrary feasible assignment proves the two capacity bounds.
Renumber using the displayed station slots and neighbor indices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Encloses
open Coloring
open Packing
open History.Reset
open scoped Classical

variable {F T : Type}
variable [Field F]
variable [Fintype T]
variable {a b x y : Wire}
variable {u N r s : ℕ}
variable {L : Fringe x y T}
variable {D : Template F}
variable {A : Attachment D}
variable {raw : A.format.obj}
variable {G : HostNet F L D.scheme.h u}
variable {B' : Border F T a b x y}
variable (q : A.Encloses raw G B')
variable (e : G.Restore N r s)

abbrev Members (z : G.V × Cell D.scheme.h) := {t // G.park t = z}

def memberKey (z : G.V × Cell D.scheme.h) : Members z ↪ B A.k where
  toFun t := q.slot t
  inj' i j he := Subtype.ext (q.distinct (i.property.trans j.property.symm) he)

omit [Field F] in
include e in
private theorem members_le (z : G.V × Cell D.scheme.h) : Fintype.card (Members z) ≤ r := by
  let f : Members z → Fin r := fun t => e.slot t.val
  have hf : Function.Injective f := fun i j h =>
    Subtype.ext (e.unique (Prod.ext (i.property.trans j.property.symm) h))
  simpa using Fintype.card_le_of_injective f hf

def number (t : T) : Fin r := rank (q.memberKey (G.park t)) (members_le e _) ⟨t, rfl⟩

theorem number_at (t : T) (z : G.V × Cell D.scheme.h) (h : G.park t = z) :
    q.number e t = rank (q.memberKey z) (members_le e z) ⟨t, h⟩ := by subst z; rfl

abbrev Rack (G : HostNet F L D.scheme.h u) (t : T) :=
  {v // ∃ i, L.tensor i = t ∧ (G.far i).1 = v}

omit [Field F] [Fintype T] in
theorem rack_near {t : T} (v : Rack G t) : v.val ∈ G.N (G.park t).1 := by
  obtain ⟨i, hf, he⟩ := v.property
  rw [← he, ← hf]
  exact G.ns _ _ (G.tether i).2.2

abbrev chart := q.core.fullChart q.full

def rackKey (t : T) : Rack G t ↪ Option (B D.scheme.d) where
  toFun v := q.chart.label (G.park t).1 v.val
  inj' i j h := Subtype.ext (q.chart.inj _ (Finset.mem_insert_of_mem (rack_near i))
    (Finset.mem_insert_of_mem (rack_near j)) h)

omit [Field F] [Fintype T] in
include e in
private theorem rack_le (t : T) : Fintype.card (Rack G t) ≤ s := by
  let f : Rack G t → Fin s := fun v => e.pin v.property.choose
  have hf : Function.Injective f := by
    intro v w h
    have hv := v.property.choose_spec
    have hw := w.property.choose_spec
    have he := (e.outlet _ _ (hv.1.trans hw.1.symm)).mp h
    exact Subtype.ext (hv.2.symm.trans ((congrArg Prod.fst he).trans hw.2))
  simpa using Fintype.card_le_of_injective f hf

def pin (i : slots x ⊕ slots y) : Fin s :=
  rank (q.rackKey (L.tensor i)) (rack_le e _) ⟨(G.far i).1, i, rfl, rfl⟩

theorem pin_at (i : slots x ⊕ slots y) (t : T) (h : L.tensor i = t) :
    q.pin e i = rank (q.rackKey t) (rack_le e _) ⟨(G.far i).1, i, h, rfl⟩ := by subst t; rfl

abbrev canonical : G.Restore N r s where
  degree := e.degree
  slot := q.number e
  unique := by
    intro i j h
    obtain ⟨hv, ht⟩ := Prod.mk.inj h
    rw [number_at q e _ _ hv, number_at q e j _ rfl] at ht
    exact congrArg Subtype.val ((rank (q.memberKey _) _).injective ht)
  pin := q.pin e
  outlet := by
    intro i j h
    rw [pin_at q e _ _ h, pin_at q e j _ rfl, (rank (q.rackKey _) _).injective.eq_iff, Subtype.ext_iff]
    have he : (G.far i).2 = (G.far j).2 :=
      (G.tether i).2.1.trans ((congrArg (fun t => (G.park t).2) h).trans (G.tether j).2.1.symm)
    exact ⟨fun k => Prod.ext k he, congrArg Prod.fst⟩
  pins := Restore.pins q.chart e.degree

include q in
theorem place_inj : Function.Injective G.units.place := by
  intro i j h
  apply Sum.inl.inj (β := T)
  apply q.pres.vertex.injective
  rw [q.internal, q.internal, h]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Encloses
end

/-!
# Template and load codes on a restored board

At a site with ports, round the arity up to the existing positive
floor. This only lowers the charge and makes it computable from the
same record as the tensor.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing
open Finset
open scoped Classical

def amount (u n : ℕ) : ℝ := if n = 0 then 0 else max (n : ℝ) u

theorem amount_ge (u n : ℕ) : (n : ℝ) ≤ amount u n := by
  unfold amount; split <;> simp_all

variable {F : Type}
variable [Field F]
variable (S : Scheme F)

abbrev template (m h u : ℕ) : Template F where
  scheme := Script.scheme S m h
  count := (script S).width
  load j := amount u (∑ s, Script.size ((script S).serial.symm j) s)
  park _ := 0
  past _ := 0
  order := .refl _

variable {S}
variable {T : Type}
variable [Fintype T]
variable {a b x y : Wire}
variable {u N r s m : ℕ}
variable {L : Fringe x y T}
variable {D : Template F}
variable {A : Attachment D}
variable {raw : A.format.obj}
variable {G : HostNet F L D.scheme.h u}
variable {B' : Border F T a b x y}
variable (q : A.Encloses raw G B')
variable (e : G.Restore N r s)
variable (hl : ∀ i, G.src i ≠ G.dst i)
variable (E : Directory e.adj m)

local notation "C" => e.route B' q.tether
local notation "f" => e.frame B' q.tether q.place_inj hl
local notation "U" => template A.scheme m D.scheme.h u

abbrev board : Rounds.Board F a b D.scheme.h where
  V := e.Space
  diagram := (C).graph
  place := Prod.swap
  one := Prod.swap_injective
  adj := e.adj
  sym := Tether.adj_symm e.sw G.C G.cs
  edge := e.route_support B' q.tether
  charge v := amount u ((C).graph.arity v)
  cover _ := amount_ge _ _

def name : Cell D.scheme.h × e.Space ↪ B m × B D.scheme.h × B 0 where
  toFun z := (E.host z.2, cellIndex _ z.1, 0)
  inj' _ _ he := Prod.ext ((cellIndex _).injective (congrArg (fun v => v.2.1) he))
    (E.host.injective (congrArg Prod.fst he))

def dataAt (v : Cell D.scheme.h × e.Space) := (f).encode q.pres (fun i j => E.index i.2 j.2) v

def tape (i : B m) (j : B D.scheme.h) : Script A.scheme :=
  Function.extend (name e E) (dataAt q e hl E) (fun _ => Script.vacant A.scheme) (i, j, 0)

def display : (U).format.obj :=
  let label i j := (script A.scheme).serial (tape q e hl E i j)
  (fun i => (E.nav i, label i), fun i =>
    ((decide (i ∈ Set.range E.host), false), fun j => (E.flags i j, E.flags i j), label i))

theorem tape_at (v : Cell D.scheme.h × e.Space) :
    tape q e hl E (E.host v.2) (cellIndex _ v.1) = dataAt q e hl E v :=
  (name e E).injective.extend_apply _ _ v

theorem show_label (v : (U).scheme.Vtx) :
    (U).scheme.pattern (display q e hl E).1 v = Script.pattern (tape q e hl E v.1 v.2.1) :=
  congrArg (fun i => Script.pattern i) ((script A.scheme).serial.symm_apply_apply _)

def written : Written (f) q.pres (display q e hl E).1 where
  vertex := name e E
  index i j := E.index i.2 j.2
  dir := q.directed
  code v := by
    rw [show_label]
    exact congrArg (fun i => Script.pattern i) (tape_at q e hl E v)
  idle v hv := by
    obtain ⟨i, j, k⟩ := v
    have : k = 0 := Fin.eq_zero k
    subst k
    rw [show_label]
    exact congrArg (fun a => Script.pattern a)
      (Function.extend_apply' (dataAt q e hl E) (fun _ => Script.vacant A.scheme) _ hv)
  nav i b := by
    have hi := e.route_support B' q.tether i
    cases b
    · exact Prod.ext (E.nav_link _ _ hi.2) (Prod.ext (congrArg (cellIndex _) hi.1.symm) rfl)
    · exact Prod.ext (E.nav_link _ _ (Tether.adj_symm _ _ G.cs _ _ hi.2))
        (Prod.ext (congrArg (cellIndex _) hi.1) rfl)

def presents : (U).Presents (display q e hl E) (board (D := D) q e) where
  pres := (written q e hl E).presentation
  host := E.host
  vertex _ := rfl
  directed := (written q e hl E).directed
  live _ := decide_eq_true_iff
  closed := E.closed
  reciprocal := E.reciprocal
  edge := E.marks
  core := E.marks
  load v i := by
    change amount u (∑ j, Script.size ((script A.scheme).serial.symm
      ((script A.scheme).serial (tape q e hl E (E.host v) (cellIndex _ i)))) j) = _
    rw [Equiv.symm_apply_apply, tape_at q e hl E (i, v)]
    have ht {X Y : Type} [Fintype X] (l : X → ℝ) (g : X → Y) (hg : Function.Injective g) (x : X) :
        push g l (g x) = l x := by simp [push, hg.eq_iff]
    have hi := ht (board (D := D) q e).charge (board (D := D) q e).place (board (D := D) q e).one (i, v)
    refine Eq.trans ?_ hi.symm
    let w := written q e hl E
    have hc := Fintype.card_congr (w.seating.pin (i, v))
    simp only [Diagram.Port, Scheme.LocalPin, Fintype.card_sigma, Fintype.card_sum, card_slots, Fintype.card_fin] at hc
    refine congrArg (amount u) (Eq.trans ?_ hc.symm)
    exact sum_congr rfl fun j _ => (w.width _ j).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Data at the end of a wire-saving beat -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
open Coloring
open Packing
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}

structure Data (A : Attachment D) (N r s u : ℕ) (a b : Wire) where
  T : Type
  [finite : Fintype T]
  x : Wire
  y : Wire
  L : Fringe x y T
  G : HostNet F L D.scheme.h u
  border : Border F T a b x y
  raw : A.format.obj
  q : A.Encloses raw G border
  allocation : G.Restore N r s
  core : ∀ v, (G.C v).card ≤ 3
  loopless : ∀ i, G.src i ≠ G.dst i

attribute [instance] Data.finite

namespace Data
variable {A : Attachment D}
variable {N r s u : ℕ}
variable {a b : Wire}
variable (X Y : Data A N r s u a b)

abbrev e := X.q.canonical X.allocation
abbrev host := X.q.core.post.host
end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore
end

/-! # Matching ports and neighbors from equal short labels -/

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

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # Computing tether outlet numbers from displayed neighbors -/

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

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # The parent of each site of a directed path -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing
open Coloring
open Chain.Frame
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable {A : Attachment D}
variable {N r s u : ℕ}
variable {a b : Wire}
variable (X : Data A N r s u a b)
local notation "W" => Tether.width N r s
local notation "H" => X.route.graph

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # Matching a path between two local computations -/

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

variable {X Y}
variable {e : X.old.E}
variable {g : Y.old.E}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # A local view sufficient for restoration -/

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

namespace View
variable {X Y}
variable {v : X.G.V}
variable {w : Y.G.V}
variable {k : Cell D.scheme.h}
variable (h : X.View Y v w k)

end View
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # Comparing the original stations and visible relays of two boards -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
open Packing
open Coloring
open Chain.Frame
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable {A : Attachment D}
variable {N r s u : ℕ}
variable {a b : Wire}
variable {X Y : Data A N r s u a b}
variable {v : X.G.V}
variable {w : Y.G.V}
variable {k : Cell D.scheme.h}
variable {x : X.Space}
variable {y : Y.Space}
local notation "W" => Tether.width N r s

namespace View
variable (h : X.View Y v w k)

end View
end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data
end

/-! # Independence of a restored record from remote names -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data.View
open Packing
open Coloring
open Chain.Frame
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable {A : Attachment D}
variable {N r s u : ℕ}
variable {a b : Wire}
variable {X Y : Data A N r s u a b}
variable {v : X.G.V}
variable {w : Y.G.V}
variable {k : Cell D.scheme.h}
variable {x : X.Space}
variable {y : Y.Space}
variable (h : X.View Y v w k)
variable (l : X.Space → X.Space → B 3)
variable (t : Y.Space → Y.Space → B 3)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Restore.Data.View
end
