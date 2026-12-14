module

public import SortVsCheck.Machine.ISA

/-!
# Memory layout for key programs

Memory has `n * w + 2` cells: the input bits (key `i`, bit `j` at `pos i j`), then the
registers `ok` and `c`. Registers start with arbitrary contents; programs must not rely on them.

`scan i i' bits` compares keys `i`, `i'` from the least significant bit: `lsb` on the first
listed bit, `mid` on the rest. `scanProg i i'` scans all bits, LSB first.
-/

@[expose] public section

namespace SortVsCheck.Machine

open Cslib.Circuits

variable {n w : ℕ}

/-- Memory cell of bit `j` of key `i`. -/
def keyCell (i : Fin n) (j : Fin w) : Fin (n * w + 2) := Fin.castAdd 2 (pos i j)
/-- Register `ok`. -/
def okCell : Fin (n * w + 2) := Fin.natAdd (n * w) 0
/-- Register `c` (carry / comparison result). -/
def cCell : Fin (n * w + 2) := Fin.natAdd (n * w) 1

/-- Addresses `(ok, c, key i bit j, key i' bit j)`. -/
def addr (i i' : Fin n) (j : Fin w) : Fin 4 → Fin (n * w + 2) :=
  ![okCell, cCell, keyCell i j, keyCell i' j]

/-- Instruction `o` on bit `j` of keys `i`, `i'`. -/
def ins (o : CmpOp) (i i' : Fin n) (j : Fin w) : Instr cmpISA (n * w + 2) := (o, addr i i' j)

/-- Compare keys `i`, `i'` over the listed bits (first listed = least significant). -/
def scan (i i' : Fin n) : List (Fin w) → List (Instr cmpISA (n * w + 2))
  | [] => []
  | j :: js => ins .lsb i i' j :: js.map (ins .mid i i')

/-- Bits from least to most significant. -/
def lsbFirst (w : ℕ) : List (Fin w) := (List.finRange w).reverse

/-- Full comparison of keys `i`, `i'`: afterwards `c = [key i ≤ key i']`. -/
def scanProg (i i' : Fin n) : List (Instr cmpISA (n * w + 2)) := scan i i' (lsbFirst w)

/-- Load the input into memory; registers get arbitrary (here: copies of bit 0) values. -/
def load (h : 0 < n * w) : Fin (n * w + 2) → Fin (n * w) :=
  Fin.addCases id fun _ => ⟨0, h⟩

/-- The keys stored in memory. -/
def keysOf (y : Fin (n * w + 2) → Bool) : Fin (n * w) → Bool := fun p => y (Fin.castAdd 2 p)

end SortVsCheck.Machine
