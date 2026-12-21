module

public import SortVsCheck.CircTest
public import Lean.Data.Json

/-! `lake exe degsix FILE...`: for each circuit JSON file ({"n","w","circuits":[[[a,b,tt],...],...]}),
assert every circuit is a two-key sorter, print the number of circuits, the minimum over circuits of
`maxDeg` (max over levels j and constants c of `degCount`), and the distribution. -/

open Lean SortVsCheck.CircTest

public def main (args : List String) : IO Unit := do
  for path in args do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let n ← IO.ofExcept (j.getObjValAs? Nat "n")
    let w ← IO.ofExcept (j.getObjValAs? Nat "w")
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    let gss := cs.map fun c => c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
    let mut hist : Array Nat := Array.replicate 64 0
    for gs in gss do
      assert! isSorter n w gs
      let d := maxDeg n w gs
      hist := hist.set! d (hist[d]! + 1)
    let mn := (List.range 64).find? (fun d => hist[d]! > 0)
    let dist := (List.range 64).filter (fun d => hist[d]! > 0) |>.map (fun d => (d, hist[d]!))
    IO.println s!"{path}: circuits {gss.size}, all sorters (asserted), min maxDeg {mn}, distribution {dist}"
