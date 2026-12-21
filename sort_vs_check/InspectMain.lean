module

public import SortVsCheck.CircTest
public import Lean.Data.Json

/-! `lake exe inspect FILE`: (a) the gates counted at no pair (best ties), with their inputs;
(b) every circuit with `maxDeg = 6`: its gates and, per pair, the counted gates with the rule. -/

open Lean SortVsCheck.CircTest

def desc (n w : Nat) (gs : List (Nat × Nat × Nat)) (roles : List String) (x : Nat) : String :=
  if x < n then s!"in(level {x / 2}, key {x % 2})" else s!"g{x - n}:{roles[x - n]!}"

def rule (n : Nat) (T : Array Nat) (g : Nat × Nat × Nat) (j : Nat) (c : Bool) : String :=
  let M := tieMask n j c
  let x := T[g.1]!
  let y := T[g.2.1]!
  if (g.1 < n && g.1 / 2 == j) || (g.2.1 < n && g.2.1 / 2 == j) then "reader"
  else if constOn M x || constOn M y then "const-input"
  else "twin"

public def main (args : List String) : IO Unit := do
  for path in args do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let n ← IO.ofExcept (j.getObjValAs? Nat "n")
    let w ← IO.ofExcept (j.getObjValAs? Nat "w")
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    let mut unc : List String := []
    for c in cs do
      let gs := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
      let pg := perGate n w gs
      let roles := pg.map (·.1)
      for (k, (role, cnt)) in (List.range gs.length).zip pg do
        if cnt == 0 then
          let g := gs[k]!
          unc := s!"role {role}, tt {g.2.2}, inputs [{desc n w gs roles g.1}] [{desc n w gs roles g.2.1}]" :: unc
      if maxDeg n w gs == 6 || cs.size ≤ 3 then
        IO.println s!"circuit ({gs.length} gates, maxDeg {maxDeg n w gs}): {gs}"
        let T := evalC n gs
        for l in List.range w do
          let cb := bestC n gs l
          let cnted := gs.zipIdx.filter fun (g, _) => degAt n T g l cb
          IO.println s!"   pair {l}, c = {cb}: {cnted.map fun (g, k) => (k, rule n T g l cb)}"
    IO.println s!"{path}: uncounted gates {unc.length}"
    for u in unc.eraseDups do IO.println s!"   {unc.count u}x {u}"
