module

public import SortVsCheck.Defs

/-! # Sanity tests of the definitions on small concrete circuits. -/

@[expose] public section

namespace SortVsCheck.Tests
open Cslib.Circuits SortVsCheck

/-- A `B₂` gate applying `f` to wires `a` and `b`. -/
def g2 {n s : ℕ} (f : Bool → Bool → Bool) (a b : Wire n s) : Line (fullSignature 2 Bool) n s :=
  ⟨.fn fun v => f (v 0) (v 1), fun k => if k.val = 0 then a else b⟩

/-- n = 2, w = 1: (AND, OR) sorts two bits. -/
def sort21 : Circuit (fullSignature 2 Bool) (2 * 1) (2 * 1) :=
  ⟨(Program.empty.gate (g2 and (.input 0) (.input 1))).gate (g2 or (.input 0) (.input 1)),
    fun k => .gate ⟨k.val, k.isLt⟩⟩

/-- n = 2, w = 1: (OR, AND) outputs the two bits in decreasing order. -/
def rev21 : Circuit (fullSignature 2 Bool) (2 * 1) (2 * 1) :=
  ⟨(Program.empty.gate (g2 or (.input 0) (.input 1))).gate (g2 and (.input 0) (.input 1)),
    fun k => .gate ⟨k.val, k.isLt⟩⟩

/-- n = 2, w = 1: one gate `a ≤ b`. -/
def check21 : Circuit (fullSignature 2 Bool) (2 * 1) 1 :=
  ⟨Program.empty.gate (g2 (fun a b => !a || b) (.input 0) (.input 1)), fun _ => .gate 0⟩

/-- `val` reads most significant bit first: 110 is 6, 011 is 3. -/
example : val (fun j : Fin 3 => decide (j.val < 2)) = 6 ∧ val (fun j : Fin 3 => decide (0 < j.val)) = 3 := by
  decide +kernel

example : Sorts B2 sort21 := by decide +kernel
example : ¬ Sorts B2 rev21 := by decide +kernel
example : ¬ Sorts B2 (Circuit.id _ (2 * 1)) := by decide +kernel
example : ChecksSorted B2 check21 := by decide +kernel
example : sort21.size = 2 ∧ check21.size = 1 := by decide +kernel

/-- n = 3, w = 1: `(x₀ ≤ x₁) ∧ (x₁ ≤ x₂)`, three gates (`2n - 3`). -/
def check31 : Circuit (fullSignature 2 Bool) (3 * 1) 1 :=
  ⟨((Program.empty.gate (g2 (fun a b => !a || b) (.input 0) (.input 1))).gate
      (g2 (fun a b => !a || b) (.input 1) (.input 2))).gate (g2 and (.gate 0) (.gate 1)),
    fun _ => .gate 2⟩

/-- n = 3, w = 1 with the last comparison missing: not a checker. -/
def bad31 : Circuit (fullSignature 2 Bool) (3 * 1) 1 :=
  ⟨Program.empty.gate (g2 (fun a b => !a || b) (.input 0) (.input 1)), fun _ => .gate 0⟩

example : ChecksSorted B2 check31 := by decide +kernel
example : ¬ ChecksSorted B2 bad31 := by decide +kernel

/-- n = 2, w = 2: ripple comparison of `(x₀ x₁) ≤ (x₂ x₃)`, most significant bit first,
five gates (`4w - 3`). -/
def check22 : Circuit (fullSignature 2 Bool) (2 * 2) 1 :=
  ⟨((((Program.empty.gate (g2 (fun a b => !a || b) (.input 1) (.input 3))).gate
      (g2 xor (.input 0) (.input 2))).gate (g2 xor (.gate 0) (.input 2))).gate
      (g2 and (.gate 1) (.gate 2))).gate (g2 xor (.gate 0) (.gate 3)),
    fun _ => .gate 4⟩

/-- The same circuit reading the keys least significant bit first: not a checker, so the spec
does fix the bit order. -/
def check22_wrongEndian : Circuit (fullSignature 2 Bool) (2 * 2) 1 :=
  ⟨((((Program.empty.gate (g2 (fun a b => !a || b) (.input 0) (.input 2))).gate
      (g2 xor (.input 1) (.input 3))).gate (g2 xor (.gate 0) (.input 3))).gate
      (g2 and (.gate 1) (.gate 2))).gate (g2 xor (.gate 0) (.gate 3)),
    fun _ => .gate 4⟩

example : ChecksSorted B2 check22 := by decide +kernel
example : ¬ ChecksSorted B2 check22_wrongEndian := by decide +kernel
example : check31.size = 3 ∧ check22.size = 5 := by decide

end SortVsCheck.Tests
