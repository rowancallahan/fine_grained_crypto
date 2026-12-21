module

public import SortVsCheck.PairRule
public import Lean.Data.Json

/-! `lake exe pairrule [-v] FILE…`: per rule, min score and number of circuits with score < 6
(every circuit asserted to be a two-key sorter). `-v`: per-circuit pair profile and rule choices. -/

open Lean SortVsCheck.CircTest

public def main (args : List String) : IO Unit := do
  let verbose := args.contains "-v"
  for path in args.filter (· ≠ "-v") do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let n ← IO.ofExcept (j.getObjValAs? Nat "n")
    let w ← IO.ofExcept (j.getObjValAs? Nat "w")
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    let gss := cs.map fun c => c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
    let mut mins : Array Nat := Array.replicate rules.length 1000
    let mut fails : Array Nat := Array.replicate rules.length 0
    for gs in gss do
      assert! isSorter n w gs
      let T := evalC n gs
      let sc := (List.range w).map (score n T gs)
      let mut line := s!"  size {gs.length} D per pair (top..bottom, max over c) {sc}"
      for (r, i) in rules.zipIdx do
        let jj := ruleJ n w T gs r
        let s := score n T gs jj
        mins := mins.set! i (min mins[i]! s)
        if s < 6 then fails := fails.set! i (fails[i]! + 1)
        line := line ++ s!" {r}:j{jj}={s}"
      if verbose then IO.println line
    IO.println s!"{path}: w {w}, circuits {gss.size} (all sorters, asserted)"
    for (r, i) in rules.zipIdx do
      IO.println s!"    {r}: min {mins[i]!}, below 6: {fails[i]!}"
