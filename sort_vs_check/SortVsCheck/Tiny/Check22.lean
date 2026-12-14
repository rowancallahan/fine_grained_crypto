module

public import SortVsCheck.CheckerExact
public import Mathlib.Tactic.IntervalCases

/-!
# Two 2-bit keys: a `B₂` checker needs 5 gates (WIP)
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Chk22

/-- Index of a point of `{0,1}^3`. -/
def idx (x : Fin 3 → Bool) : ℕ := (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat

theorem idx_lt (x : Fin 3 → Bool) : idx x < 8 := by
  unfold idx
  have h0 := Bool.toNat_le (x 0)
  have h1 := Bool.toNat_le (x 1)
  have h2 := Bool.toNat_le (x 2)
  omega

/-- The function with truth table `n`. -/
def tbl (n : ℕ) : BF 3 := fun x => n.testBit (idx x)

def lit (s : Bool) (a : ℕ) : ℕ := if s then 255 ^^^ a else a

theorem tbl_lit (s : Bool) (a : ℕ) : tbl (lit s a) = fun x => xor s (tbl a x) := by
  funext x
  have h := idx_lt x
  cases s
  · simp [lit]
  · simp only [lit, tbl, ite_true, Nat.testBit_xor]
    generalize idx x = i at h
    have : (255 : ℕ).testBit i = true := by interval_cases i <;> decide
    rw [this]

theorem tbl_and (a b : ℕ) : tbl (a &&& b) = fun x => tbl a x && tbl b x := by
  funext x; simp [tbl, Nat.testBit_and]

theorem tbl_xor (a b : ℕ) : tbl (a ^^^ b) = fun x => xor (tbl a x) (tbl b x) := by
  funext x; simp [tbl, Nat.testBit_xor]

theorem tbl_zero : tbl 0 = fun _ => false := by funext x; simp [tbl]

theorem tbl_x0 : tbl 170 = fun x => x 0 := by
  funext x
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [tbl, idx, h0, h1, h2] <;> decide

theorem tbl_x1 : tbl 204 = fun x => x 1 := by
  funext x
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [tbl, idx, h0, h1, h2] <;> decide

theorem tbl_x2 : tbl 240 = fun x => x 2 := by
  funext x
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [tbl, idx, h0, h1, h2] <;> decide

end Chk22
end SortVsCheck
