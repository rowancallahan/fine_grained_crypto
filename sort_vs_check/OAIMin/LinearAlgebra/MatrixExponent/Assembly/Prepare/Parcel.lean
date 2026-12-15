import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Pad
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Boundary
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.History.FaceNames
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Semiring
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Rank
import Mathlib.RingTheory.Jacobson.Ring
import OAIMin.LinearAlgebra.MatrixExponent.Spectrum.Comparison
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Place
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Transport
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.AdjoinRoot
import OAIMin.LinearAlgebra.MatrixExponent.Spectral.Path
import Mathlib.Data.Fin.Tuple.Basic
import OAIMin.LinearAlgebra.MatrixExponent.Diagram.Replacement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import OAIMin.LinearAlgebra.MatrixExponent.Prices.Space
import OAIMin.LinearAlgebra.MatrixExponent.Transcript.Match.Reciprocal

/-!
# Real and padding bits of a directed bundle

Additional bits are fixed to zero at both ends. They form at most
one extra span for each ordered pair of stations.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Finset
open Sphere.Layout
open scoped Classical

variable {F : Type}
variable {x y : Wire}
variable (G : Diagram F x y)
variable (R : ℕ)

variable [Field F]

variable (v : G.V)
variable (t : (G.pad R).End → Bool)

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

/-!
# Recognizing a parallel bundle at either endpoint

Both local patterns see the same set of ordered pairs of span
indices, counted once per wire. They can agree on one pair to carry
an extra padding span without inspecting any long host names.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Finset
open Coloring
open scoped Classical

variable {F : Type}
variable {d k e : ℕ}

namespace Pattern
variable (A : Pattern F d k e)
variable (j : B k)
variable (s : B e)

def target := (A.peer j s).map fun u => (u.1, u.2.1)
def opposite := ((A.peer j s).map fun u => u.2.2).getD 0
def mark := if A.direction j s then (A.opposite j s, s) else (s, A.opposite j s)

abbrev Slice := {t : A.Pin j // A.target j t.1 = A.target j s ∧ A.direction j t.1 = A.direction j s}
def marks := univ.image (fun t : A.Slice j s => A.mark j t.val.1)

def pick (q : Finset (B e × B e)) := if h : q.Nonempty then h.choose else (0, 0)

def extra (R : ℕ) : ℕ :=
  if 0 < A.width j s ∧ (A.target j s).isSome ∧ A.mark j s = pick (A.marks j s)
  then let n := Fintype.card (A.Slice j s); Diagram.padWidth R n - n else 0

end Pattern

namespace Scheme
variable {S : Scheme F}
variable {r : S.format.obj}
namespace Presentation
variable [Field F]
variable {x y : Wire}
variable {G : Diagram F x y}
variable (p : S.Presentation r G)
variable (hd : p.Directed)
variable (hr : S.Resolved r)

end Presentation
end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # A bijection between padding ends and their local span addresses -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Coloring
open Finset
open scoped Classical

variable {F : Type}
variable {S : Scheme F}
variable {r : S.format.obj}
variable {R : ℕ}

namespace Presentation
variable [Field F]
variable {x y : Wire}
variable {G : Diagram F x y}
variable (p : S.Presentation r G)
variable (hd : p.Directed)
variable (hr : S.Resolved r)

end Presentation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

/-!
# Padding a local pattern

A second copy of the span indices holds the extra bits. The label
and navigation records do not change, only the decoder.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type}
variable {d k e : ℕ}

namespace Pattern
def tag (e : ℕ) : Bool × B e ≃ B (e + 1) := Fintype.equivOfCardEq (by simp [pow_succ'])

variable (A : Pattern F d k e)
variable (R : ℕ)

def length (j : B k) (s : B (e + 1)) :=
  let u := (tag e).symm s
  cond u.1 (A.extra j u.2 R) (A.width j u.2)

theorem length_at (j : B k) (b : Bool) (s : B e) :
    A.length R j (tag e (b, s)) = cond b (A.extra j s R) (A.width j s) := by
  simp only [length, Equiv.symm_apply_apply]

def padded [Zero F] : Pattern F d k (e + 1) where
  width := A.length R
  direction j t := A.direction j ((tag e).symm t).2
  peer j t := (A.peer j ((tag e).symm t).2).map (fun u => (u.1, u.2.1, tag e (((tag e).symm t).1, u.2.2)))
  value j f :=
    if ∀ s (i : Fin (A.extra j s R)), f (tag e (true, s)) (i.cast (A.length_at R j true s).symm) = false
    then A.value j (fun s i => f (tag e (false, s)) (i.cast (A.length_at R j false s).symm))
    else 0

end Pattern
namespace Scheme
variable [Field F]
variable (S : Scheme F)
variable (r : S.format.obj)
variable (R : ℕ)

abbrev padded : Scheme F := { S with e := S.e + 1, decode := fun i => (S.decode i).padded R }

end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-! # Presenting the padded diagram on the original navigation network -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {x y : Wire}
variable {S : Scheme F}
variable {r : S.format.obj}
variable {G : Diagram F x y}
variable (p : S.Presentation r G)
variable (hd : p.Directed)
variable (hr : S.Resolved r)
variable (R : ℕ)

variable (hn : ∀ i, G.source i ≠ G.target i)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-!
# Short records for a group of stations

A record contains the old labels, the bin numbers, and remote
addresses expressed relative to the child host. Bin zero holds the
exterior identities. A row with bin number zero is inactive.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
open Coloring
open scoped Classical

variable {F : Type}
variable {m d h k e u : ℕ}

abbrev destination (d k u : ℕ) := Format.pair (.addr d) (.pair (.addr k) (.addr u))

abbrev entry (S : Scheme F) (d k u : ℕ) :=
  Format.pair (.addr k) (.pair (.addr S.ℓ) (.vec S.e (destination d k u)))

abbrev record (S : Scheme F) (d k u : ℕ) := Format.vec u (entry S d k u)

abbrev Index (u e : ℕ) := Bool × B u × B e

def index (u e : ℕ) : Index u e ≃ B (u + e + 1) := Fintype.equivOfCardEq (by simp [Index, pow_succ', pow_add])

variable (S : Scheme F)
variable (w : (record S d k u).obj)

abbrev slot (i : B u) := (w i).1
abbrev label (i : B u) := S.decode (w i).2.1
abbrev external (i : B u) (s : B S.e) := (label S w i).peer 0 s = none

def accepts (j : B k) (b : Bool) (i : B u) (s : B S.e) : Prop :=
  slot S w i ≠ 0 ∧ ((j = 0 ∧ external S w i s) ∨ (j = slot S w i ∧ b = false))

def length (j : B k) (p : Index u S.e) :=
  if accepts S w j p.1 p.2.1 p.2.2 then (label S w p.2.1).width 0 p.2.2 else 0

def link (j : B k) (p : Index u S.e) : Option (B d × B k × B (u + S.e + 1)) :=
  if 0 < length S w j p then
    let i := p.2.1
    let s := p.2.2
    if j = 0 then
      if p.1 then some (0, slot S w i, index _ _ (false, i, s)) else none
    else match (label S w i).peer 0 s with
      | none => some (0, 0, index _ _ (true, i, s))
      | some t =>
        let v := (w i).2.2 s
        some (v.1, v.2.1, index _ _ (false, v.2.2, t.2.2))
  else none

def side (p : Index u S.e) :=
  let b := (label S w p.2.1).direction 0 p.2.2
  cond p.1 (!b) b

abbrev size (j : B k) (s : B (u + S.e + 1)) := length S w j ((index _ _).symm s)

def read (j : B k) (t : ∀ s, Fin (size S w j s) → Bool) (b : Bool) (i : B u) (s : B S.e) (l : ℕ) :=
  let a := index _ _ (b, i, s)
  if h : l < size S w j a then t a ⟨l, h⟩ else false

variable [Field F]

def factor (j : B k) (t : Bool → B u → B S.e → ℕ → Bool) (i : B u) : F :=
  if slot S w i = 0 then 1 else
  if j = 0 then
    if ∀ s, external S w i s → ∀ l : Fin ((label S w i).width 0 s), t false i s l = t true i s l
      then 1 else 0
  else if j = slot S w i then (label S w i).value 0 (fun s l => t false i s l) else 1

def pattern : Pattern F d k (u + S.e + 1) where
  width := size S w
  direction _ s := side S w ((index _ _).symm s)
  peer j s := link S w j ((index _ _).symm s)
  value j t := ∏ i, factor S w j (read S w j t) i

abbrev scheme (m d h k u : ℕ) : Scheme F where
  m := m
  d := d
  h := h
  k := k
  e := u + S.e + 1
  ℓ := (record S d k u).width
  decode i := pattern S ((record S d k u).serial.symm i)

abbrev Frame (S : Scheme F) (m d h k u : ℕ) := Fmt.rows m d h (record S d k u)

def encode (r : (Frame S m d h k u).obj) : (scheme S m d h k u).format.obj :=
  fun i => ((r i).1, fun j => (record S d k u).serial ((r i).2 j))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
end
