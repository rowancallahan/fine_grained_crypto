import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Compute
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
import Mathlib.GroupTheory.Perm.ViaEmbedding
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Hold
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

/-!
# A controlled payload transfer

Local pointers gather bits from a bank into packets. A permutation
of packets at each scale pairs their ends, and the mask pins unused
output bits to zero. Only the packet indices are global addresses.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring

abbrev Fmt.raw (I : Type) [Fintype I] : Format := ⟨I → Bool, I, Equiv.refl _⟩

structure Channels (A D : Format) where
  I : Type
  [fi : Fintype I]
  localWidth : I → ℕ
  bank : ∀ i, B (localWidth i) → Option (A.pins ⊕ D.pins)
  Levels : Type
  [fl : Fintype Levels]
  count : Levels → ℕ
  size : Levels → ℕ
  tap : ∀ k, B (count k) → Fin (size k) → Option (Σ i, B (localWidth i))

attribute [instance] Channels.fi Channels.fl

namespace Channels
variable {A D : Format}
variable (S : Channels A D)

end Channels
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Channel slots at variable capacities

A slot of depth `s` participates at every packet width `2^i`
with `i ≤ s`. Each endpoint reserves at most twice its capacity at
each scale, regardless of the number of neighbors. The extra local
address bit allows padding.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

structure Bank (A D : Format) where
  Slot : Type
  [finite : Fintype Slot]
  depth : Slot → ℕ
  atBit : ∀ i, B (depth i) → A.pins ⊕ D.pins

attribute [instance] Bank.finite

namespace Bank
variable {A D : Format}
variable (P : Bank A D)
variable (k d : ℕ)

abbrev AtDepth (i : ℕ) := {s // i ≤ P.depth s}
abbrev lanes (i : ℕ) (s : P.AtDepth i) := min d (2 ^ (P.depth s.val + 1 - i))
abbrev Port (i : ℕ) := Σ s : P.AtDepth i, Fin (P.lanes d i s)
abbrev Level := {i : Fin (k + 1) // Nonempty (P.Port d i)}
abbrev Endpoint := Σ i : P.Level k d, P.AtDepth i.1.val

def count (i : P.Level k d) : ℕ := Nat.clog 2 (Fintype.card (P.Port d i.1.val) + 1)

def index (i : P.Level k d) : P.Port d i.1.val ↪ B (P.count k d i) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb
    ((Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)))

def localWidth (i : P.Endpoint k d) := P.depth i.2.val + 1

private def decode {n : ℕ} (i : B (n + 1)) : Option (B n) :=
  if h : i.val < 2 ^ n then some ⟨i.val, h⟩ else none

theorem lanes_fit (i : ℕ) (s : P.AtDepth i) :
    P.lanes d i s * 2 ^ i ≤ 2 ^ (P.depth s.val + 1) := by
  calc
    _ ≤ 2 ^ (P.depth s.val + 1 - i) * 2 ^ i := Nat.mul_le_mul_right _ (min_le_right _ _)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_succ_of_le s.2)]

def bitIndex (i : P.Endpoint k d) :
    Fin (P.lanes d i.1.1.val i.2) × B i.1.1.val ↪ B (P.localWidth k d i) :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (P.lanes_fit d i.1.1.val i.2))

def channels : Channels A D where
  I := P.Endpoint k d
  localWidth := P.localWidth k d
  bank i a := (decode a).map (P.atBit i.2.val)
  Levels := P.Level k d
  count := P.count k d
  size i := 2 ^ i.1.val
  tap i a b := Function.extend (P.index k d i)
    (fun x => some ⟨⟨i, x.1⟩, P.bitIndex k d ⟨i, x.1⟩ (x.2, b)⟩) (fun _ => none) a

variable {P k d}
variable (M : P.Plan k d)

end Bank
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Packing disjoint contacts of one size

The length class and ordinal determine the physical lane. Disjoint
use of bits bounds the number of occupied lanes of each size.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank

open Coloring
open scoped Classical
variable {A D : Format}
variable (P : Bank A D)
variable (k d : ℕ)

namespace Links
variable {P k d}
variable (L : P.Links k d)

variable (i : P.Level k d)
variable (s : P.AtDepth i.1.val)

end Links
end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end

/-!
# Reserving a packet for a pair of ports

Round the actual transmission length up to a power of two. The unused packet
positions read zero. Ports outside the pairing match themselves.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank

open Coloring
open scoped Classical
variable {A D : Format}
variable (P : Bank A D)
variable (k d : ℕ)

namespace Links
variable {P k d}
variable (L : P.Links k d)

end Links
end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end

/-!
# Assigning active channel lanes

Unlike payload hosts, empty channels do not take a seat.
The largest address is never a positive length's level, so it can
serve as the bucket for every inactive or padded channel.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

namespace PackRank

variable {p w : ℕ}

def bucket (x : B w) : B w := if 0 < x then code x else ⊤

def lanes (x : B p → B w) (i : B p) := (code (x i), groupRank (bucket ∘ x) i)

end PackRank

namespace Bank.Links

variable {A D : Format}
variable {P : Bank A D}
variable {k d p w : ℕ}
variable (L : P.Links k d)

end Bank.Links
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

/-!
# Local gathers and global checks

The addresses of a gather refer only to the local bank. A single
hidden bit is shared by all constant-zero taps. Every other hidden
bit is the output of exactly one deterministic gather.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Channels

open Coloring
open Install
open scoped Classical

variable {A D : Format}
variable (S : Channels A D)

variable (q : S.control.obj)
variable (x : A.obj)
variable (y : D.obj)
variable (z : S.Hidden → Bool)

variable (F : Type)
variable [Field F]

def localCost (n : ℕ) := 2 ^ n * (100 + (n + 1)) ^ 8

end OAI.LinearAlgebra.MatrixExponent.Assembly.Channels
end

/-!
# Total cost of reserving all the smaller channels

Global addresses are paid per endpoint. The bit volume, including
dummy packets in the dyadic lists, is bounded by the total capacity
times the number of levels and ports.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Bank

open Coloring
open scoped Classical

variable {A D : Format}
variable (P : Bank A D)
variable (k d : ℕ)

def capacity := ∑ i, 2 ^ P.depth i

theorem level_count : Fintype.card (P.Level k d) ≤ k + 1 :=
  (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

private theorem slot_sum (s : ℕ) :
    (∑ i : P.AtDepth s, 2 ^ P.depth i.val) ≤ P.capacity := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => s ≤ P.depth i)) Finset.mem_filter_univ
    (fun i => 2 ^ P.depth i)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem level_sum (f : P.Level k d → ℕ) {Q : ℕ} (h : ∀ i, f i ≤ Q) :
    ∑ i, f i ≤ (k + 1) * Q := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] using
    Nat.mul_le_mul_right Q (P.level_count k d)

theorem local_volume :
    (∑ i, 2 ^ P.localWidth k d i) ≤ (k + 1) * (2 * P.capacity) := by
  rw [Fintype.sum_sigma]
  apply P.level_sum k d
  intro i
  simp only [localWidth, pow_succ', ← Finset.mul_sum]
  exact Nat.mul_le_mul_left 2 (P.slot_sum i.1.val)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Bank
end
