import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Select
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Boundary
import OAIMin.LinearAlgebra.MatrixExponent.Packing.Frame
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Serial
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.History.FaceNames
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Hold
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Compute
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
import Mathlib.GroupTheory.Perm.ViaEmbedding
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.VectorSort
import OAIMin.LinearAlgebra.MatrixExponent.Tagged.SortBack
import OAIMin.LinearAlgebra.MatrixExponent.Install.Weight
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Route.Restore
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Route.Choices
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.Vector
import Mathlib.Data.Fin.VecNotation
import OAIMin.LinearAlgebra.MatrixExponent.Install.Products
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Seats
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Route.Packets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAIMin.LinearAlgebra.MatrixExponent.Shaving.Defs
import OAIMin.LinearAlgebra.MatrixExponent.Control.BucketNet
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.Add
import Mathlib.Algebra.Group.Fin.Basic
import OAIMin.LinearAlgebra.MatrixExponent.Routing.Control.Keys
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Match.Reciprocal
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.AppendAddress
import OAIMin.LinearAlgebra.MatrixExponent.BatchDescent.PortRelay

/-!
# Joining a controller to its data path

The controller may have a weighted sum of possible outputs. Contract
only its command block against the transfer operation. New metadata
and transferred payload remain available for the next stage.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel

open Coloring
open scoped Classical
variable {F : Type}
variable [Field F]
variable {u m n : ℕ}
variable {L : Set (Table F)}
variable {X Y C A B : Format}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel
end

/-!
# Computing loads from local span widths

No exterior bit identifier or global neighbor name enters a count.
The two ends of a loop both contribute to the internal degree.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open Packing
open scoped Classical

variable {F T : Type}
variable {m d k e : ℕ}

def Pattern.volume (P : Pattern F d k e) (inside : Bool) :=
  ∑ i, if (P.peer 0 i).isSome = inside then P.width 0 i else 0

namespace Scheme
variable (S : Scheme F)
variable (r : S.format.obj)

private theorem by_span (v : B S.m) (c : B S.h) (inside : Bool) :
    ∑ q : S.Pin r, (if q.1.1 = (v, c, 0) ∧ (S.peer r q.1).isSome = inside then 1 else 0) =
      (S.decode ((r v).2 c)).volume inside := by
  change (∑ q : Σ p : S.Span, Fin (S.width r p), _) = _
  rw [Fintype.sum_sigma]
  change (∑ p : S.Span, ∑ _ : Fin (S.width r p),
    if p.1 = (v, c, 0) ∧ (S.peer r p).isSome = inside then (1 : ℕ) else 0) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single ((v, c, 0) : S.Vtx)]
  · unfold Pattern.volume
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [peer, Option.isSome_map, true_and]
    rfl
  · intro i hi
    simp [hi]

namespace Posting
variable [Field F]
variable {S r}
variable {x y : Wire}
variable {L : Fringe x y T}
variable {u h : ℕ}
variable {G : HostNet F L h u}
variable (p : S.Posting r G)
variable (v : G.V × Cell h)

def atBlock := S.decode ((r (p.host v.1)).2 (p.block v.2))

private theorem end_at (t : G.diagram.End) :
    (p.toSeating.ends t).1.1 = (p.host v.1, p.block v.2, 0) ↔ G.units.place (G.diagram.station t) = v := by
  obtain ⟨⟨w, i⟩, rfl⟩ := G.diagram.portEquiv.surjective t
  rw [p.toSeating.ends_at, Diagram.station_port]
  change p.vertex w = _ ↔ _
  rw [p.vertex_eq]
  simp only [Prod.mk.injEq, p.host.injective.eq_iff, p.block.injective.eq_iff, and_true]
  exact Prod.ext_iff.symm

private theorem tabs (i : G.diagram.E) :
    (S.peer r (p.toSeating.ends (.inl (.inr i))).1).isSome = true ∧
    (S.peer r (p.toSeating.ends (.inr (.inr i))).1).isSome = true := by
  rw [(p.internal i).1, (p.proper _ _ (p.internal i).1).1]
  exact ⟨rfl, rfl⟩

theorem internal_volume : (p.atBlock v).volume true = degree G.pair v * u := by
  unfold atBlock
  rw [← S.by_span r, ← p.toSeating.ends.sum_comp]
  simp only [Fintype.sum_sum_type, p.input, p.output, (p.tabs _).1, (p.tabs _).2, Option.isSome_none,
    Bool.false_eq_true, and_false, ite_false, Finset.sum_const_zero, zero_add, and_true, p.end_at]
  rw [← degree_bundle G.pair u v, degree_sum, ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv G.units.bits _ _ fun i => ?_
  change (if G.units.place (G.diagram.source i) = v then 1 else 0) +
    (if G.units.place (G.diagram.target i) = v then 1 else 0) = _
  rw [G.units.left, G.units.right]
  unfold arityCost HostNet.pair
  congr

theorem exterior_volume : (p.atBlock v).volume false = G.tetherLoad v := by
  unfold atBlock
  rw [← S.by_span r, ← p.toSeating.ends.sum_comp]
  simp only [Fintype.sum_sum_type, p.input, p.output, (p.tabs _).1, (p.tabs _).2, Option.isSome_none,
    Bool.true_eq_false, and_false, ite_false, Finset.sum_const_zero, add_zero, and_true, p.end_at]
  unfold HostNet.tetherLoad Packing.exterior
  simp only [Fintype.card_subtype, Finset.card_filter]
  congr

end Posting
end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# A weighted stage controller and an independent payload transfer

The controller never reads exterior bits. It writes the new state
and commands, charges the scalar factors, and rejects spare selector
words. Only legal commands need to specify a transfer.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Encoding
open Coloring
open Transcript
open scoped Classical

universe v
variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {I J : Type v}
variable {G : I → Diagram F x y}
variable {H : J → Diagram F x y}
variable (E : Encoding G)
variable (D : Encoding H)
variable {C T : Format}
variable {u m n : ℕ}
variable {L : Set (Table F)}

variable (R : Selected E.snapshot D.snapshot C)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Encoding
end

/-!
# A weighted scalar-withdrawal stage

One common short table is used at every occurrence. Physical labels,
the supplemental record, and all external bits pass through unchanged.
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
variable {u n : ℕ}
variable {L : Set (Table F)}

theorem Transforms.of_action {X Y : Snapshot.{v} F x y} (q : X.state → Y.state)
    (c : X.state → F) (f : X.port.obj → Y.port.obj) (w : X.port.obj → F)
    (h : Action F u L X.port Y.port f w n)
    (he : ∀ i a b, X.eval i a b = c i * Y.eval (q i) a b)
    (hf : ∀ i a b, f (X.encode i a b) = Y.encode (q i) a b)
    (hw : ∀ i a b, w (X.encode i a b) = c i) : Transforms F u L X Y n := by
  refine ⟨_, h, fun i => ⟨Unit, inferInstance, fun _ => q i, fun _ => c i, ?_, ?_⟩⟩
  · intro a b
    simp only [he, Fintype.sum_unique]
  · intro a b t
    simp only [hf, hw, Fintype.sum_unique]

namespace Encoding
variable {G : I → Diagram F x y}
variable (E : Encoding G)

end Encoding
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # A cut through a bundle exposes its full width -/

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

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-!
# Payload and header costs

The field extension is used for station weights. A tagged permutation
over the ground field already gives the required graph over the extension.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open Transcript
open scoped Classical
variable {F K : Type}
variable [Field F]
variable [Field K]
variable [Algebra F K]

variable (m V k m' V' k' d : ℕ)

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Exterior transfer between snapshots

An exterior position has a name independent of the snapshot. The
two boundary bijections therefore determine a permutation between
the occupied prefixes of the banks.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

namespace Payload
variable {a b c a' b' c' d : ℕ}
variable {x : Payload a b c}
variable {y : Payload a' b' c'}

end Payload

namespace Encoding

universe v
variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {I J : Type v}
variable {G : I → Diagram F x y}
variable {H : J → Diagram F x y}
variable (E : Encoding G)
variable (D : Encoding H)

end Encoding
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Contiguous spans in one channel bank

The weighted prefix includes exactly the earlier order indices in the
same contact. Equal order indices are never counted against one
another, so inactive rows can safely duplicate any index.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open Finset

variable {w p n : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! Compute strict weighted prefixes by looking up the start of the sorted run. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open Finset
variable {w k n : ℕ}

variable (F : Type)
variable [Field F]
variable {t : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-!
# Channel starts

Subtract the prefix in contact order from the prefix in lexicographic
(contact, position) order. Modular arithmetic suffices even if the sum
across different channels overflows.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan

open Coloring
open Finset
variable {w p n t : ℕ}

variable (F : Type)
variable [Field F]

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! Generate the channel totals and contiguous fragment runs. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open Finset
variable (F : Type)
variable [Field F]
variable {w p n t : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Computing bank offsets and lengths from the ordered spans -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open Finset

variable {w p n : ℕ}
variable (x : (entries w p n).obj)

variable (F : Type)
variable [Field F]

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Recording coincidences among paths from one host -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring
variable (F : Type)
variable [Field F]
variable {m q t : ℕ}

theorem cheap_equal (hm : m ≤ t) (hq : 2 ^ q ≤ t) :
    Cheap F m t (Rows m q) (.vec m (Format.vec q (.vec q .bit)))
      (fun a x i j => decide (a x i = a x j)) 25 := by
  have cols (i j : B q) := ((column F hm hq i).pair (column F hm hq j)).zip
  have test (i j : B q) := (cols i j).comp (Cheap.map _ (fun _ => cheap_eq F hm))
  have all := Cheap.share _ (fun i => Cheap.share _ (test i) hq) hq
  let X := Format.vec q (.vec q (.vec m .bit))
  let Y := Format.vec m (Format.vec q (.vec q .bit))
  have hb : Y.width ≤ 2 ^ m * (100 + t) ^ 2 := by
    simp only [Y, Format.width_vec]
    rw [Format.width_bit, mul_one]
    apply Nat.mul_le_mul_left
    nlinarith only [Nat.mul_le_mul hq hq]
  have hc : X.width = Y.width := by simp only [X, Y, Format.width_vec]; ring
  have copy : Cheap F m t X Y (fun a x i j => a i j x) 3 :=
    Cheap.project F (hc.le.trans hb) hb (fun z => (z.2.1, z.2.2.1, z.1, z.2.2.2)) fun _ _ => rfl
  exact (all.comp copy).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end
