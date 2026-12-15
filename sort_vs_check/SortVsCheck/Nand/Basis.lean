module

public import SortVsCheck.Margins

/-!
# SIDE STATEMENT: NAND basis

The same sorter-versus-checker question with every gate a 2-input NAND; every gate counts.
(The main statement stays the `B2` basis.) `Sorts` and `ChecksSorted` are generic in the
signature and interpretation, so they are reused as is.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck

/-- SIDE STATEMENT: NAND basis. One binary gate symbol. -/
abbrev nandSig : Signature where
  Op := Unit
  Arity _ := 2

/-- SIDE STATEMENT: NAND basis. The gate is `!(a && b)`. -/
abbrev nandI : Interpretation nandSig Bool := fun _ v => !(v 0 && v 1)

/-- SIDE STATEMENT: NAND basis. Strict separation with NAND-only circuits, size = gate count. -/
def StrictSeparationNand (n w : ℕ) : Prop :=
  ∃ K : Circuit nandSig (n * w) 1, ChecksSorted nandI K ∧
    ∀ S : Circuit nandSig (n * w) (n * w), Sorts nandI S → K.size < S.size

/-! ### Tiny circuits, built from a list of gates (wire `k < N` is input `k`, then gates). -/

/-- Wire number `k` (inputs first, then gates in order); out-of-range falls back to input 0. -/
def wr (N g : ℕ) [NeZero N] (k : ℕ) : Wire N g :=
  if h : k < N then .input ⟨k, h⟩ else if h2 : k - N < g then .gate ⟨k - N, h2⟩
  else .input ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩

/-- Build a NAND circuit from a gate list `(a, b)` and output wire numbers. -/
def mk (N m : ℕ) [NeZero N] (l : List (ℕ × ℕ)) (outs : Fin m → ℕ) : Circuit nandSig N m :=
  let r := l.foldl (fun (acc : Σ g, Program nandSig N g) ab =>
    ⟨acc.1 + 1, acc.2.gate ⟨(), ![wr N acc.1 ab.1, wr N acc.1 ab.2]⟩⟩) ⟨0, .empty⟩
  ⟨r.2, fun j => wr N r.1 (outs j)⟩

/-- 2 keys of 1 bit: gates 2 = nand(a,b), 3 = AND, 4 = nand(a,a), 5 = nand(b,b), 6 = OR. -/
def sort21 : Circuit nandSig (2 * 1) (2 * 1) :=
  mk 2 2 [(0, 1), (2, 2), (0, 0), (1, 1), (4, 5)] ![3, 6]

/-- 2 keys of 1 bit: `a ≤ b` is `nand(a, nand(b,b))`. -/
def check21 : Circuit nandSig (2 * 1) 1 := mk 2 1 [(1, 1), (0, 2)] ![3]

/-- 3 keys of 1 bit: `(a ≤ b) ∧ (b ≤ c)`; 6 gates. -/
def check31 : Circuit nandSig (3 * 1) 1 :=
  mk 3 1 [(1, 1), (0, 3), (2, 2), (1, 5), (4, 6), (7, 7)] ![8]

example : Sorts nandI sort21 := by decide
example : ChecksSorted nandI check21 := by decide
example : ChecksSorted nandI check31 := by decide
example : sort21.size = 5 ∧ check21.size = 2 ∧ check31.size = 6 := by decide
example : ¬ Sorts nandI (Circuit.id _ (2 * 1)) := by decide

end SortVsCheck.Nand
