module

public import SortVsCheck.CircTest
public import Lean.Data.Json

/-! `lake exe masktest FILE...`: count (circuit, t, c) satisfying `maskedTopHyp`, and for those the
classification `tieClasses` of the gates degenerate under the top tie at `c`. -/

open Lean SortVsCheck.CircTest

public def main (args : List String) : IO Unit := do
  for path in args do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let n ← IO.ofExcept (j.getObjValAs? Nat "n")
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    let gss := cs.map fun c => c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
    let mut hits : List (Nat × Nat × Nat × Nat) := []
    let mut cases := 0
    let mut stats : List (Nat × Nat × Bool) := []
    for gs in gss do
      for t in [0, 1] do
        for c in [false, true] do
          cases := cases + 1
          stats := maskedTopStats n gs t c :: stats
          if maskedTopHyp n gs t c then hits := tieClasses n gs c :: hits
    IO.println s!"{path}: (circuit,t,c) cases {cases}, hypothesis holds in {hits.length}"
    for k in stats.eraseDups do
      IO.println s!"   stats (readers of t', XOR-type among them, some gate = ±t') = {k}: {stats.count k}"
    let keys := hits.eraseDups
    for k in keys do
      IO.println s!"   (const-input, twin-input, other-local, non-local) = {k}: {hits.count k}"
