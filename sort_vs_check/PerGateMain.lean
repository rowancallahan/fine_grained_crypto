module

public import SortVsCheck.CircTest
public import Lean.Data.Json

/-! `lake exe pergate FILE...`: histogram of (gate role, number of pairs whose best tie counts the gate). -/

open Lean SortVsCheck.CircTest

public def main (args : List String) : IO Unit := do
  for path in args do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let n ← IO.ofExcept (j.getObjValAs? Nat "n")
    let w ← IO.ofExcept (j.getObjValAs? Nat "w")
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    let mut h : List (String × Nat) := []
    for c in cs do
      h := perGate n w (c.toList.map fun g => (g[0]!, g[1]!, g[2]!)) ++ h
    IO.println s!"{path}: gates {h.length}"
    for k in (h.eraseDups.mergeSort fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))) do
      IO.println s!"   role {k.1}, counted for {k.2} pairs: {h.count k}"
