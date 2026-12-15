import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Attachment.Factor
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.FreezeInput.Retain
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Compute
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.AppendAddress
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Attachment.Frame

/-! # Uniqueness of the moved span corresponding to a given old span -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open Packing
open BatchDescent
open scoped Classical

variable {F T : Type}
variable [Field F]
variable {x y a b : Wire}
variable {D Y : Template F}
variable {A : Attachment D}
variable {k m : ℕ}
variable {u v : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L D.scheme.h u}
variable {H : HostNet F L Y.scheme.h v}
variable {Z : Border F T a b x y}
variable {r : A.format.obj}
variable {s : Y.format.obj}

namespace Scheme.Posting
variable {S : Scheme F}
variable {w : S.format.obj}
variable (p : S.Posting w G)

theorem end_zero (j : G.diagram.End) : (p.toSeating.ends j).1.1.2.2 = 0 := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.diagram.portEquiv.surjective j
  rw [p.toSeating.ends_at]
  exact congrArg (fun x => x.2.2) (p.vertex_eq v)

theorem boundary_zero (j : slots x ⊕ slots y) : (p.toPresentation.boundary j).val.1.1.2.2 = 0 := by
  cases j <;> exact p.end_zero _

end Scheme.Posting

namespace Attachment.Relocation.Moves
variable [Fintype T]
variable {R : A.Relocation Y k}
variable {q : A.Encloses r G Z}
variable {p : Y.Encodes s H}
variable {slot : T → B k}
variable (h : R.Moves q p slot)
variable {M : Trail.Move D.scheme Y.scheme m}
variable (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "U" => A.transport Y k
local notation "Sp" => Scheme.Span (scheme U)
local notation "src" => q.core.post.toPresentation.boundary
local notation "dst" => p.post.toPresentation.boundary

include h move in
private theorem previous_cases {j : Sp} {w : A.scheme.Span} (he : R.previous r M j = some w) :
    (∃ i, j = (U).fromCore (dst i).val.1 ∧ w = A.fromCore (src i).val.1) ∨
    (∃ t l, j = (frozen p slot t, A.outer Y l) ∧ w = (q.pres.vertex (.inr t), l)) := by
  rcases j with ⟨⟨v, c, d⟩, z⟩
  by_cases hd : d = 0
  · subst d
    simp only [previous, ↓reduceIte] at he
    by_cases hz : z ∈ Set.range (A.inner Y)
    · obtain ⟨l, rfl⟩ := hz
      rw [(A.inner Y).injective.extend_apply] at he
      let x : Y.scheme.Span := ((v, c, 0), l)
      have hx : (M.read x).isSome := by
        by_contra! hn
        have he' : (M.previous x).map A.fromCore = some w := he
        cases hm : M.read x <;> simp [Trail.Move.previous, hm] at he' hn
      obtain ⟨i, hi⟩ := move.active _ hx
      change (M.previous x).map A.fromCore = some w at he
      rw [← hi, (move.mapped i).1] at he
      exact .inl ⟨i, congrArg (U).fromCore hi.symm, (Option.some.inj he).symm⟩
    · rw [Function.extend_apply' _ _ _ hz] at he
      cases he
  · simp only [previous, ite_eq_right hd] at he
    by_cases hz : z ∈ Set.range (A.outer Y)
    · obtain ⟨l, rfl⟩ := hz
      rw [(A.outer Y).injective.extend_apply] at he
      obtain ⟨i, hi, hw⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨t, rfl⟩ := R.active q _ _ hi
      exact .inr ⟨t, l, Prod.ext ((R.kept_iff q p slot h _ t).mp hi) rfl, hw.symm⟩
    · rw [Function.extend_apply' _ _ _ hz] at he
      cases he

private theorem separate (t : T) (l : B A.e) (x : D.scheme.Span) :
    (q.pres.vertex (.inr t), l) ≠ A.fromCore x := by
  rw [q.frozen]
  exact fun he => q.positive t (congrArg (fun y => y.1.2.2) he)

include h move in
theorem previous_inner (i : slots x ⊕ slots y) (j : Sp) :
    R.previous r M j = some (A.fromCore (src i).val.1) ↔ j = (U).fromCore (dst i).val.1 := by
  constructor
  · intro he
    rcases h.previous_cases move he with ⟨u, rfl, hu⟩ | ⟨t, l, _, ht⟩
    · have hs : (src i).val.1 = (src u).val.1 := by
        have h₁ := congrArg (fun t => t.1.1) hu
        have h₂ := congrArg (fun t => t.1.2.1) hu
        have h₃ := (q.core.post.boundary_zero i).trans (q.core.post.boundary_zero u).symm
        exact Prod.ext (Prod.ext h₁ (Prod.ext h₂ h₃)) (A.coreSpan.injective (congrArg Prod.snd hu))
      exact congrArg (U).fromCore (move.same hs).symm
    · exact (separate t l _ ht.symm).elim
  · rintro rfl
    rw [R.previous_core _ _ _ (p.post.boundary_zero i), (move.mapped i).1]
    rfl

end Attachment.Relocation.Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Reading the old peer through canonical neighboring stations -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open Packing
open BatchDescent
open scoped Classical

variable {F T : Type}
variable [Field F]
variable [Fintype T]
variable {x y a b : Wire}
variable {D Y : Template F}
variable {A : Attachment D}
variable {k m : ℕ}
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

namespace Relocation
variable {live : B Y.scheme.m → B Y.scheme.h → Bool}
variable {M : Trail.Move D.scheme Y.scheme m}
local notation "U" => A.transport Y k
local notation "W" => scheme U
local notation "edges" => R.links r s M
local notation "out" => rows U (R.write r s live edges)

namespace Moves
variable (h : R.Moves q p slot)
variable (ok : WriteActive p live)
variable (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "seated" => h.seating ok edges
local notation "new" => Scheme.Seating.ends seated
local notation "old" => q.pres.toSeating.ends

end Moves
end Relocation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Internal connections are read directly from the new core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation.Moves
open Coloring
open Packing
open BatchDescent
open scoped Classical

variable {F T : Type}
variable [Field F]
variable [Fintype T]
variable {x y a b : Wire}
variable {D Y : Template F}
variable {A : Attachment D}
variable {k m : ℕ}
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
variable {M : Trail.Move D.scheme Y.scheme m}
variable (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "U" => A.transport Y k
local notation "W" => scheme U
local notation "edges" => R.links r s M
local notation "out" => rows U (R.write r s live edges)
local notation "seated" => h.seating ok edges
local notation "new" => Scheme.Seating.ends seated
local notation "orig" => p.post.toSeating.ends

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation.Moves
end

/-!
# A compact code for transported attachment labels

The station mask determines where to read each old selector. Only
occupied frozen seats need space for selectors. The core selector,
station numbers, and link fields remain unchanged.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment

open Coloring
open Packing
open scoped Classical

variable {k N ℓ : ℕ}

variable {F : Type}
variable {D : Template F}
variable (A : Attachment D)
variable (Y : Template F)
variable (k N : ℕ)

variable [Field F]

variable {A Y k N}
variable {r : (A.transport Y k).format.obj}

variable {T : Type}
variable [Fintype T]
variable {x y a b : Wire}
variable {u : ℕ}
variable {L : Fringe x y T}
variable {G : HostNet F L Y.scheme.h u}
variable {Z : Border F T a b x y}

namespace Data
variable (s : (A.transport Y k).Data a b u)
variable (h : A.Sparse Y k N s.raw)

end Data
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # One common label-compression table for a whole frame -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment

open Coloring

variable {F : Type}
variable [Field F]
variable {D : Template F}
variable (A : Attachment D)
variable (Y : Template F)
variable (k N : ℕ)

variable {A Y k N}
variable {u v : ℕ}
variable {L : Set (Table F)}
variable (hu : 3 ≤ u)
variable (hf : A.shrinkWidth Y k N ≤ u)
variable (hl : A.shrinkGate Y k N ∈ L)

include hu
include hf
include hl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Locating the predecessor of a span using only short indices -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open Packing
open BatchDescent
open scoped Classical

variable {F : Type}
variable {D Y : Template F}
variable (A : Attachment D)
variable {k p : ℕ}

variable (self : B p)
variable (x : (A.bundle Y k p).obj)

namespace Query
variable {A}
variable (q : Query A Y k p)
variable (self : B p)
variable (i : B Y.scheme.m)
variable (j : B Y.scheme.h)

local notation "X" => q.received self i j

variable [Field F]
variable (hs : q.M.nav i self = q.R.parent i)

end Query
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Inspecting endpoint labels without long host names in any block -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
variable {F : Type}
variable {D Y : Template F}
variable (A : Attachment D)
variable (Y : Template F)
variable (k p : ℕ)

variable {A Y k p}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-!
# Identifying the remote tether endpoint

A shared Boolean mask compares the old host names. Block, seat
and span comparisons take place entirely on the short records.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing
open Coloring
open BatchDescent
open scoped Classical

variable {F : Type}
variable [Field F]
variable {D Y : Template F}
variable {A : Attachment D}
variable {k p : ℕ}
variable (self : B p)
variable (x : (A.Review Y k p).obj)

namespace Query
variable (q : Query A Y k p)
variable (self : B p)
variable (hs : ∀ i, q.M.nav i self = q.R.parent i)
variable (i : B Y.scheme.m)
variable (j : B Y.scheme.h)

local notation "X" => q.review self i j
local notation "W" => q.received self i j

end Query
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Tether connections and untouched exterior pins after reattachment -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open Packing
open BatchDescent
open scoped Classical

variable {F T : Type}
variable [Field F]
variable [Fintype T]
variable {x y a b : Wire}
variable {D Y : Template F}
variable {A : Attachment D}
variable {k m : ℕ}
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

namespace Relocation.Moves
variable (h : R.Moves q p slot)
variable {live : B Y.scheme.m → B Y.scheme.h → Bool}
variable (ok : WriteActive p live)
variable {M : Trail.Move D.scheme Y.scheme m}
variable (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)

local notation "U" => A.transport Y k
local notation "W" => scheme U
local notation "edges" => R.links r s M
local notation "out" => rows U (R.write r s live edges)
local notation "seated" => h.seating ok edges
local notation "new" => Scheme.Seating.ends seated
local notation "old" => q.pres.toSeating.ends

end Relocation.Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

/-! # Reattaching the unchanged border after moving the core -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation.Moves
open Coloring
open Packing
open BatchDescent
open scoped Classical

variable {F T : Type}
variable [Field F]
variable [Fintype T]
variable {x y a b : Wire}
variable {D Y : Template F}
variable {A : Attachment D}
variable {k m : ℕ}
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
variable {M : Trail.Move D.scheme Y.scheme m}
variable (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)
variable (full : Y.full = true)

local notation "links" => R.links r s M

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation.Moves
end

/-!
# Preserving the height of the exterior bit bank

Each exterior bit belongs to a frozen member. All the bits stored
at a new host came from its one parent, so the old height suffices.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation
open Coloring
open Packing
open BatchDescent
open scoped Classical

variable {F T : Type}
variable [Field F]
variable [Fintype T]
variable {x y a b : Wire}
variable {D Y : Template F}
variable {A : Attachment D}
variable {k m : ℕ}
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
variable {M : Trail.Move D.scheme Y.scheme m}
variable (move : M.Agrees q.core.post.toPresentation p.post.toPresentation)
variable (full : Y.full = true)

namespace Moves
local notation "U" => A.transport Y k
local notation "r'" => R.write r s live (R.links r s M)

end Moves
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Relocation
end
