module

public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Computability.Circuit.Full
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

/-!
# Sorting vs checking: definitions

Circuits, evaluation and size are CSLib's (`Cslib.Circuits.Circuit`, `Circuit.eval`,
`Circuit.size`). A circuit is a straight-line program (a DAG with sharing) plus designated
output wires; `size` is the number of gates; inputs and outputs are free.

Everything else here is elementary.

Input layout: `n` keys of `w` bits as a vector of `n * w` bits. Bit `j` of key `i` sits at
position `i * w + j`. Bit `0` is the most significant.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

/-- The full binary basis `B₂`: every gate is an arbitrary function of two wires, or a constant.
Each gate costs 1. -/
abbrev B2 : Interpretation (fullSignature 2 Bool) Bool := fullInterpretation

/-- The De Morgan basis: AND, OR, NOT and constants. Each gate (including NOT) costs 1. -/
abbrev DeMorgan : Interpretation Boolean.signature Bool := Boolean.interpretation

/-- Position of bit `j` of key `i`: `i * w + j`. -/
def pos {n w : ℕ} (i : Fin n) (j : Fin w) : Fin (n * w) :=
  ⟨i * w + j, by
    have hi : (i : ℕ) + 1 ≤ n := i.isLt
    have hj : (j : ℕ) < w := j.isLt
    calc (i : ℕ) * w + j < i * w + w := by omega
      _ = (i + 1) * w := (Nat.succ_mul _ _).symm
      _ ≤ n * w := Nat.mul_le_mul_right w hi⟩

/-- Key `i` of the input `x`, as its `w` bits. -/
def key {n w : ℕ} (x : Fin (n * w) → Bool) (i : Fin n) : Fin w → Bool :=
  fun j => x (pos i j)

/-- The number written by a bit string, most significant bit first:
`val (b₀ … b_{w-1}) = 2 * val (b₀ … b_{w-2}) + b_{w-1}`. -/
def val : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | w + 1, b => 2 * val (fun j : Fin w => b j.castSucc) + (b (Fin.last w)).toNat

/-- The keys of `x` are in non-decreasing order. -/
def SortedKeys {n w : ℕ} (x : Fin (n * w) → Bool) : Prop :=
  ∀ i j : Fin n, i ≤ j → val (key x i) ≤ val (key x j)

/-- The keys of `y` are a rearrangement of the keys of `x`. -/
def Rearrangement {n w : ℕ} (x y : Fin (n * w) → Bool) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ i, key y i = key x (π i)

/-- **Sorting spec.** On every input, the output keys are a rearrangement of the input keys
in non-decreasing order. -/
def Sorts {σ : Signature} (I : Interpretation σ Bool) {n w : ℕ}
    (C : Circuit σ (n * w) (n * w)) : Prop :=
  ∀ x, Rearrangement x (C.eval I x) ∧ SortedKeys (C.eval I x)

/-- **Checking spec.** The single output is 1 exactly when the input keys are in non-decreasing
order. -/
def ChecksSorted {σ : Signature} (I : Interpretation σ Bool) {n w : ℕ}
    (C : Circuit σ (n * w) 1) : Prop :=
  ∀ x, C.eval I x 0 = true ↔ SortedKeys x

instance {n w : ℕ} (x : Fin (n * w) → Bool) : Decidable (SortedKeys x) := by
  unfold SortedKeys; infer_instance

instance {n w : ℕ} (x y : Fin (n * w) → Bool) : Decidable (Rearrangement x y) := by
  unfold Rearrangement; infer_instance

instance {σ : Signature} (I : Interpretation σ Bool) {n w : ℕ} (C : Circuit σ (n * w) (n * w)) :
    Decidable (Sorts I C) := by
  unfold Sorts; infer_instance

instance {σ : Signature} (I : Interpretation σ Bool) {n w : ℕ} (C : Circuit σ (n * w) 1) :
    Decidable (ChecksSorted I C) := by
  unfold ChecksSorted; infer_instance

end SortVsCheck
