import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Select
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Compute
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.SpanTiles
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Volumes

/-!
# Selector validation before a partial computation

Only the first part of the network is specified on invalid selector
words. Subsequent stages need satisfy their contracts only on the
codes written by the branch selector.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {u m n : ℕ}
variable {L : Set (Table F)}
variable {X Y : Snapshot.{v} F x y}
variable {C D : Format}

theorem Transforms.checked (hu : 3 ≤ u) (R : Selected X Y C)
    (head : X.state → C.obj → Val x → Val y → D.obj)
    (first : Computes F u L (X.port.pair C) D
      (fun p : (X.state × C.obj) × Val x × Val y => (X.encode p.1.1 p.2.1 p.2.2, p.1.2))
      (fun p => head p.1.1 p.1.2 p.2.1 p.2.2) (fun p => if ((R.index p.1.1).read p.1.2).isSome then 1 else 0) m)
    (second : Computes F u L D Y.port
      (fun p : (Σ s, R.choice s) × Val x × Val y => head p.1.1 ((R.index p.1.1).write p.1.2) p.2.1 p.2.2)
      (fun p => Y.encode (R.next p.1.1 p.1.2) p.2.1 p.2.2)
      (fun p => R.scalar p.1.1 p.1.2) n) :
    Transforms F u L X Y (m + n + 4 * C.width) := by
  let _ := Fintype.ofFinite D.obj
  obtain ⟨f, hf, ef⟩ := first
  obtain ⟨g, hg, eg⟩ := second
  refine Transforms.of_selector hu R (hf.comp hg) fun s a b c t => ?_
  have hc := ef ((s, c), a, b)
  dsimp only at hc
  simp only [hc, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases h : (R.index s).read c with
  | none => simp
  | some i =>
    rw [(R.index s).valid _ _ |>.mp h]
    simp only [Option.isSome_some, ite_true, Option.elim_some, one_mul]
    exact eg (⟨s, i⟩, a, b) t

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Running a command generator and moving the named exterior bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {I : Type*}
variable {w s t : ℕ}
variable {L : Set (Table F)}
variable {X Y C A B : Format}
variable {x : I → X.obj}
variable {y : I → Y.obj}
variable {c : I → C.obj}
variable {a : I → A.obj}
variable {b : I → B.obj}
variable {weight : I → F}

variable {m V k m' V' k' p l n v c₁ c₂ : ℕ}
local notation "Ch" => PeerLayout.S m V k m' V' k' (2 ^ p)
local notation "Cmd" => Payload.Script m m' p l n

universe v
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Redistributing exposed spans to children of the same parent

A fixed table reads the old label and the block index. Its output
specifies the channel, length, and relative order at both ends.
The bank offsets are then prefix sums in the two displayed orders.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type}
variable (S : Scheme F)
variable (z w l : ℕ)

namespace SpanProgram
abbrev Paths := Format.vec l (SpanPlan.header w z (S.h + l))
abbrev Response := Format.pair (Paths S z w l) (.vec z (Paths S z w l))
abbrev Question := Format.pair (.addr S.ℓ) (.addr S.h)
abbrev Grid (A : Format) := Format.vec S.m (.vec S.h A)
abbrev Bank := SpanPlan.Ports S.m (S.m + z) (SpanPlan.entries w z (S.h + l)) (SpanPlan.entries w z (S.h + l))
end SpanProgram

namespace SpanProgram
variable {S z w l}
local notation "I" => Question S
local notation "O" => Response S z w l

variable (g : SpanProgram S z w l)
variable (x : S.format.obj)

variable [Field F]

def cost (S : Scheme F) (z w l : ℕ) :=
  4 * (S.format.width + 34 * (Grid S (Question S)).width) +
    2 ^ S.m * (2 ^ S.h * (1 + (Question S).width + (Response S z w l).width)) +
    4 * ((Grid S (Response S z w l)).width + 2 * (Bank S z w l).width) +
    4 * SpanPlan.emitCost S.m (S.m + z) w z (S.h + l)

end SpanProgram
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! A sort and one parallel table read return the children's declarations. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
open Coloring

variable (F : Type)
variable [Field F]
variable (w z n : ℕ)
local notation "h" => depth z n
local notation "l" => 4 + 3 * (z + n + w)
local notation "M" => header w z n
local notation "C" => Format.vec (depth z n) (header w z n)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
end

section
/-!
# Counting the controls for child payload transfers

The long address term is paid only per host and contact. The
per-occurrence arithmetic cost uses only the short coordinates.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring

namespace SpanPlan

variable (m m' w p n : ℕ)

private theorem width_row : (Row w p n).width = w + 2 ^ p * w + 2 ^ n * (p + 3 * w) := by
  simp only [Row, Fragments.Input, Fragments.Entry, Intervals.span, Format.width_pair, Format.width_vec, Format.width_addr]
  ring

theorem emit_price : emitCost m m' w p n =
    (2 ^ m + 2 ^ m') * (2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140 + 35 * (w + 2 ^ p * w + 2 ^ n * (p + 3 * w))) +
      34 * 2 ^ (m + p) * (m' + p) := by
  have hs : (Payload.Script m m' p w n).width =
      (2 ^ m + 2 ^ m') * (Row w p n).width + 2 ^ (m + p) * (m' + p) := by
    simp only [Payload.Script, PeerLayout.input, PeerLayout.lengths, Row, Fragments.Input,
      Format.width_pair, Format.width_vec, Format.width_addr]
    ring
  rw [emitCost, hs, Ports, Format.width_pair, Format.width_vec, Format.width_vec, width_row]
  generalize (100 + (2 * n + p + w)) ^ 140 = B
  ring

end SpanPlan

namespace SpanProgram
variable {F : Type}
variable (S : Scheme F)
variable (z w l : ℕ)

theorem price : cost S z w l =
    4 * 2 ^ S.m * (2 ^ S.d * S.m) +
    2 ^ (S.m + S.h) * (1 + 4 * S.ℓ + 137 * (S.ℓ + S.h) + 13 * (1 + 2 ^ z) * 2 ^ l * (z + w + (S.h + l))) +
    4 * SpanPlan.emitCost S.m (S.m + z) w z (S.h + l) := by
  simp only [cost, Scheme.format, Grid, Question, Response, Paths, Bank,
    SpanPlan.Ports, SpanPlan.entries, SpanPlan.header, Format.width_pair, Format.width_vec, Format.width_addr, pow_add]
  ring

end SpanProgram
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Exterior spans tile both banks in logical order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {S U : Scheme F}
variable {x : S.format.obj}
variable {y : U.format.obj}
variable {a b : Wire}
variable {G H : Diagram F a b}
variable {p : S.Presentation x G}
variable {q : U.Presentation y H}
variable {z w n : ℕ}

namespace Spec

variable {child : B U.m ≃ B S.m × B z}
variable {shift : S.Span → U.Span}
variable {skip : S.Span → ℕ}
variable {left right : S.Span → B n}
variable {send : Entries S.m w z n}
variable {take : Entries U.m w z n}
variable (h : Spec p q child shift skip left right send take)
include h

end Spec
end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Matching the source and child entries of each exterior span -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open scoped Classical

namespace Spec
variable {F : Type}
variable [Field F]
variable {S U : Scheme F}
variable {x : S.format.obj}
variable {y : U.format.obj}
variable {a b : Wire}
variable {G H : Diagram F a b}
variable {p : S.Presentation x G}
variable {q : U.Presentation y H}
variable {z w n : ℕ}
variable {child : B U.m ≃ B S.m × B z}
variable {shift : S.Span → U.Span}
variable {skip : S.Span → ℕ}
variable {left right : S.Span → B n}
variable {send : Entries S.m w z n}
variable {take : Entries U.m w z n}
variable (h : Spec p q child shift skip left right send take)
include h

end Spec
end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Prefix-sum offsets fill the exterior bank exactly -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Tiles
open Coloring
open Finset
open scoped Classical

variable {F : Type}
variable [Field F]
variable {S : Scheme F}
variable {r : S.format.obj}
variable {a b : Wire}
variable {G : Diagram F a b}
variable {p : S.Presentation r G}
variable {z w n V k : ℕ}
variable {x : Entries S.m w z n}
variable {row : Edge a b → B n}
variable {off : Edge a b → ℕ}
variable (h : Tiles p x row off)
variable (hs : S.Fits r V k)
variable (hk : k < w)
include h
include hs
include hk

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Tiles
end

/-!
# Transfer of independent exterior bits

The two prefix sums give each bit its physical address. Matching
rows by the old span index ensures the same bit is read at both ends
even when the destination merges spans or changes block numbers.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Spec
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {S U : Scheme F}
variable {x : S.format.obj}
variable {y : U.format.obj}
variable {a b : Wire}
variable {G H : Diagram F a b}
variable {p : S.Presentation x G}
variable {q : U.Presentation y H}
variable {z w n V k V' k' : ℕ}
variable {child : B U.m ≃ B S.m × B z}
variable {shift : S.Span → U.Span}
variable {skip : S.Span → ℕ}
variable {left right : S.Span → B n}
variable {send : Entries S.m w z n}
variable {take : Entries U.m w z n}
variable (h : Spec p q child shift skip left right send take)
variable (hx : S.Fits x V k)
variable (hy : U.Fits y V' k')
variable (hs : k < w)
variable (ht : k' < w)
include h

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Spec
end
