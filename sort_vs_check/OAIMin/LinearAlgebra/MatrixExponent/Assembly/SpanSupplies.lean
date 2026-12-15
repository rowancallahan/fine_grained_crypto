import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Group.Fin.Basic
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.History.BoardPush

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
variable {F : Type} [Field F] {x y : Wire} {u m n : ℕ} {L : Set (Table F)}
  {X Y : Snapshot.{v} F x y} {C D : Format}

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

variable {F : Type} [Field F] {I : Type*} {w s t : ℕ} {L : Set (Table F)}
  {X Y C A B : Format} {x : I → X.obj} {y : I → Y.obj} {c : I → C.obj}
  {a : I → A.obj} {b : I → B.obj} {weight : I → F}

variable {m V k m' V' k' p l n v c₁ c₂ : ℕ}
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

/-! A sort and one parallel table read return the children's declarations. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
open Coloring

variable (F : Type) [Field F] (w z n : ℕ)
local notation "l" => 4 + 3 * (z + n + w)
end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
end

/-! # Exterior spans tile both banks in logical order -/

/-! # Matching the source and child entries of each exterior span -/

/-! # Prefix-sum offsets fill the exterior bank exactly -/

/-!
# Transfer of independent exterior bits

The two prefix sums give each bit its physical address. Matching
rows by the old span index ensures the same bit is read at both ends
even when the destination merges spans or changes block numbers.
-/

