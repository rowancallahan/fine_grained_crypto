module

public import SortVsCheck.CircTest
public import Lean.Data.Json

/-! `lake exe interiorloss FILE…`: for each circuit (asserted a two-key sorter), its size and the
exact class loss `max_c exactLoss n gs 1 c` of the tie at the second pair `j = 1`; per file the
minimum loss and the minimum per size. -/

open Lean SortVsCheck.CircTest

public def main (args : List String) : IO Unit := do
  for path in args do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let n ← IO.ofExcept (j.getObjValAs? Nat "n")
    let w ← IO.ofExcept (j.getObjValAs? Nat "w")
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    let mut out : List (Nat × Nat) := []
    for c in cs do
      let gs := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
      assert! isSorter n w gs
      out := out ++ [(gs.length, max (exactLoss n gs 1 false) (exactLoss n gs 1 true))]
    let mn := out.foldl (fun m p => min m p.2) 1000
    IO.println s!"{path}: w {w}, circuits {cs.size}, min interior loss {mn}, (size, loss) {out}"
