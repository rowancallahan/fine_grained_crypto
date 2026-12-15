import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Boundary
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Match.Reciprocal
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Frame
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Matching
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Compute

/-!
# Freezing hosts

A retained station keeps all its arguments in order. A span
previously paired to a removed host becomes exterior. The only
additional data per block are one status bit per neighbor and
one for the host itself.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {d k e : ℕ}

def Pattern.cut (p : Pattern F d k e) (live : Bool) (nbr : B d → Bool) : Pattern F d k e :=
  if live then { p with peer := fun v i => (p.peer v i).filter (fun j => nbr j.1) }
  else ⟨fun _ _ => 0, fun _ _ => false, fun _ _ => none, fun _ _ => 1⟩

namespace Scheme
variable (S : Scheme F)

abbrev cutCode := Format.pair (.addr S.ℓ) (.pair .bit (.vec S.d .bit))

abbrev cut : Scheme F :=
  { S with ℓ := S.cutCode.width,
           decode := fun c => let v := S.cutCode.serial.symm c
             (S.decode v.1).cut v.2.1 v.2.2 }

variable (r : S.format.obj)
variable (live : B S.m → Bool)

def remove : S.cut.format.obj :=
  fun v => ((r v).1, fun i => S.cutCode.serial ((r v).2 i, live v, live ∘ (r v).1))

local notation "cutR" => S.remove r live

theorem pattern_cut (v : S.Vtx) :
    S.cut.pattern cutR v = (S.pattern r v).cut (live v.1) (live ∘ (r v.1).1) := by
  simp only [pattern, remove, cut, Equiv.symm_apply_apply]

theorem table_removed (v : S.Vtx) (h : live v.1 ≠ true) (x : S.cut.LocalPin cutR v → Bool) :
    S.cut.table cutR v x = 1 := by
  have he := S.pattern_cut r live v
  rw [Pattern.cut, ite_eq_right h] at he
  have hh (q : Pattern F S.d S.k S.e)
      (hq : q = ⟨fun _ _ => 0, fun _ _ => false, fun _ _ => none, fun _ _ => 1⟩)
      (x : ∀ i, Fin (q.width v.2.2 i) → Bool) : q.value v.2.2 x = 1 := by cases hq; rfl
  exact hh _ he _

end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Retaining all bit ordinals in the core of a frozen diagram
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring
open Packing
open scoped Classical

variable {F : Type}
variable [Field F]
variable {S : Scheme F}
variable {r : S.format.obj}
variable {x y : Wire}
variable {G : Diagram F x y}
variable (p : S.Presentation r G)
variable (Z : Freeze G)
variable (live : B S.m → Bool)
variable (hl : ∀ v, live (p.vertex v).1 = true ↔ ¬Z.frozen v)

local notation "R" => S.remove r live

local notation "q" => p.seats Z live hl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-!
# Starting wire-saving subrounds with ordered core packets
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring
open Packing
open scoped Classical

variable {F V : Type}
variable [Field F]
variable [Fintype V]
variable {S : Scheme F}
variable {r : S.format.obj}
variable {x y : Wire}
variable {G : Diagram F x y}
variable (p : S.Presentation r G)
variable (Z : Freeze G)
variable (live : B S.m → Bool)
variable (hl : ∀ v, live (p.vertex v).1 = true ↔ ¬Z.frozen v)
variable {u h : ℕ}
variable (hd : p.Directed)
variable (hw : ∀ e : Z.Internal, S.width r (p.wirePin e.val false).1 = u)
variable (H : Z.Frame V h)
variable (hu : 0 < u)
variable (L : Fringe Z.x Z.y Z.Fixed)
variable (hL : L.tensor = Z.border.tensor)

local notation "q" => p.freeze Z live hl
local notation "dir" => p.freeze_directed Z live hl hd
local notation "size" => p.freeze_uniform Z live hl hw

local notation "Q" => p.coreHost Z live hl hd hw H hu L hL
local notation "R" => S.remove r live

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-! # Looking up short movement records at the other end of each stub -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring

variable {d h e k ℓ t : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

/-! # Selecting six party addresses from the two paired endpoint records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Match
open Coloring
open scoped Classical

variable {d h e k ℓ : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Match
end

/-! # Lexicographic rank of a span at a host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Coloring
open Finset
open scoped Classical

variable {F : Type}
variable (S : Scheme F)
variable {l : ℕ}

def row (hl : S.k + S.e ≤ l) (t : S.Span) : B (S.h + l) :=
  (Match.rowIndex S.h l).symm (t.1.2.1, ((Match.rowIndex S.k S.e).symm
    (t.1.2.2, t.2)).castLE (Nat.pow_le_pow_right (by decide) hl))

abbrev spanOrd := S.row le_rfl

def spanItem (v : B S.m) (j : B (S.h + (S.k + S.e))) : S.Span :=
  let p := Match.rowIndex S.h (S.k + S.e) j
  let q := Match.rowIndex S.k S.e p.2
  ((v, p.1, q.1), q.2)

@[simp] theorem spanItem_spanOrd (t : S.Span) : S.spanItem t.1.1 (S.spanOrd t) = t := by
  simp [spanItem, spanOrd, row]

@[simp] theorem spanOrd_spanItem (v : B S.m) (j : B (S.h + (S.k + S.e))) :
    S.spanOrd (S.spanItem v j) = j := by
  simp [spanItem, spanOrd, row]

variable (r : S.format.obj)

variable {S r}
variable [Field F]
variable {a b : Wire}
variable {G : Diagram F a b}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# A stage boundary with exposed bits

The data are a short record per occurrence, any auxiliary state
needed by the next step, and a dyadic bank for the actual payload.
At initialization the records are constants and each position of the
bank reads at most one exterior bit.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {I : Type v}

namespace Encoding

variable {G : I → Diagram F x y}
variable (E : Encoding G)

end Encoding

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Grouped announcements

Groups sharing a neighbor list exchange their messages in one record.
Processing within each group uses its own map, so assembling the record
does not require a lookup table spanning the whole processor.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {u v n m d a s t : ℕ}
variable {L : Set (Table F)}
variable {I : Type*}
variable {A H O : Format}

abbrev Fmt.groups (m d a : ℕ) (A : Format) := Fmt.bank m d (.vec a A)

def announce (msg : A.obj → H.obj) (reply : A.obj × (B d → H.obj) → O.obj)
    (x : (Fmt.groups m d a A).obj) : (Fmt.groups m d a O).obj :=
  fun i => ((x i).1, fun j => reply ((x i).2 j, fun w => msg ((x ((x i).1 w)).2 j)))

def announceCost (m d a v n : ℕ) (A H : Format) (s t : ℕ) :=
  gatherCost m d v n + 60 * (Fmt.groups m d a A).width +
    20 * (Format.vec m (.vec d (.vec a H))).width + 2 ^ m * 2 ^ a * (s + t)

private theorem process (hu : 3 ≤ u) {f : A.obj → H.obj} (hf : Map F u L A H f s) :
    Map F u L (Fmt.groups m d a A) (Fmt.groups m d a H)
      (fun x i => ((x i).1, fun j => f ((x i).2 j)))
      (2 ^ m * (4 * (Format.vec d (.addr m)).width + 2 ^ a * s)) := by
  have keep := Map.circuit (L := L) hu (Circuit.id F (.vec d (.addr m)))
  exact Map.vec _ (fun _ => keep.par (Map.vec _ (fun _ : B a => hf)))

theorem computes_announce (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (hh : (Format.vec a H).width ≤ v)
    (X : I → (Fmt.groups m d a A).obj) (hx : ∀ i, Fmt.Reciprocal (.vec a A) (X i))
    {msg : A.obj → H.obj} {reply : A.obj × (B d → H.obj) → O.obj}
    (send : Map F u L A H msg s) (recv : Map F u L (.pair A (.vec d H)) O reply t) :
    Computes F u L (Fmt.groups m d a A) (Fmt.groups m d a O) X
      (fun i => announce (A := A) (H := H) (O := O) msg reply (X i)) (fun _ => 1)
      (announceCost m d a v n A H s t) := by
  let B₀ := Fmt.groups m d a A
  let R := Format.vec m (.vec d (.vec a H))
  let Z := Fmt.groups m d a (.pair A (.vec d H))
  let Y (j : I) : (Fmt.groups m d a H).obj :=
    fun i => ((X j i).1, fun k => msg ((X j i).2 k))
  have first := Computes.of_map (x := X) (y := Y) (process hu send) (fun _ => rfl)
  have relay := gather_neighbors (L := L) (.vec a H) hu ht hh Y hx
  have keep := Computes.of_map (x := X) (y := X) (Map.circuit (L := L) hu (Circuit.id F B₀))
    (fun _ => rfl)
  let zip (x : (Format.pair B₀ R).obj) : Z.obj :=
    fun i => ((x.1 i).1, fun j => ((x.1 i).2 j, fun w => x.2 i w j))
  have stage : Circuit F (.pair B₀ R) Z zip ((Format.pair B₀ R).width + 2 * Z.width) := by
    let pins : Z.pins → (Format.pair B₀ R).pins
      | (i, .inl q) => .inl (i, .inl q)
      | (i, .inr (j, .inl q)) => .inl (i, .inr (j, q))
      | (i, .inr (j, .inr (w, q))) => .inr (i, w, j, q)
    apply Circuit.project pins
    rintro x ⟨i, q | ⟨j, q | ⟨w, q⟩⟩⟩ <;> rfl
  have post := (Map.circuit hu stage).comp (process (m := m) (a := a) (d := d) hu recv)
  have mid := keep.pair hu (first.comp relay)
  have h := mid.comp (Computes.of_map post (y := fun i =>
    announce (A := A) (H := H) (O := O) msg reply (X i)) (fun _ => rfl))
  simp only [one_mul] at h
  refine h.mono ?_
  simp only [announceCost, B₀, R, Z, Fmt.groups, Fmt.bank, Format.width_pair, Format.width_vec]
  ring_nf
  omega

namespace Match
variable {h e k ℓ : ℕ}

end Match
end OAI.LinearAlgebra.MatrixExponent.Assembly
end
