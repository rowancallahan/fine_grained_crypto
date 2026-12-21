module

public import SortVsCheck.CircTest
public import Lean.Data.Json

/-! `lake exe tradeoff FILE...`: per circuit the gate count `r` and, per level `j`, the best
`degCount` over `c` and the best exact loss `exactLoss`; prints the counts of each tuple `(r, [D_0, …, D_{w-1}])`. -/

open Lean SortVsCheck.CircTest

public def main (args : List String) : IO Unit := do
  let mut rows : List (Nat × List Nat × List Nat) := []
  for path in args do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let n ← IO.ofExcept (j.getObjValAs? Nat "n")
    let w ← IO.ofExcept (j.getObjValAs? Nat "w")
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    for c in cs do
      let gs := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
      assert! isSorter n w gs
      rows := (gs.length, (List.range w).map (fun l => max (degCount n gs l false) (degCount n gs l true)),
        (List.range w).map fun l => max (exactLoss n gs l false) (exactLoss n gs l true)) :: rows
  for k in (rows.eraseDups.mergeSort fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1.sum ≤ b.2.1.sum))) do
    IO.println s!"r={k.1} D={k.2.1} sum={k.2.1.sum} max={k.2.1.foldl max 0} exactLoss={k.2.2} maxLoss={k.2.2.foldl max 0}: {rows.count k}"
