module

public import SortVsCheck.CircTest
public import SortVsCheck.LongCircs
public import Lean.Data.Json

/-! `lake exe isolated FILE…` (EXACT, all `2^(2w)` rows). Tie at level `j`, value `c`. A gate is
*dead* if constant on the tie cube. Level `j` is *isolated* (for `c`) if no dead gate has a directed
path (through gates) to a gate computing (±) an output of another level. Inputs are not gates.

Per circuit: the isolated `(j, c)`; for each isolated one, the live readers of `a_j, b_j` lying in the
cone of another level's output, with their co-input ("mask") `X`: its support levels, whether it is
pure prefix (levels `< j`) and whether the reader is XOR-type. Summary: isolated interior deep levels
(`2 ≤ j ≤ w − 2`), isolated bottom levels, isolated level 1, per width. -/

open Lean SortVsCheck.CircTest

def dep (n : Nat) (inp : Array Nat) (x v : Nat) : Bool :=
  let V := inp[v]!
  (x &&& (full n ^^^ V)) != ((x &&& V) >>> (2 ^ v))

def suppL (w : Nat) (inp : Array Nat) (x : Nat) : List Nat :=
  (List.range w).filter fun l => dep (2*w) inp x (2*l) || dep (2*w) inp x (2*l+1)

structure IStat where
  circuits : Nat := 0
  isoInterior : Nat := 0     -- (circuit, j, c) with 2 ≤ j ≤ w-2 isolated
  isoBottom : Nat := 0       -- j = w-1, w ≥ 3
  isoOne : Nat := 0          -- j = 1
  isoTop : Nat := 0          -- j = 0
  circWithIso : Nat := 0
  maxIsoPerCirc : Nat := 0
  masksPP : Nat := 0         -- live cone readers at isolated deep/1 levels whose mask is pure prefix
  masksOther : Nat := 0
  failDeepAny : Nat := 0     -- circuits (w ≥ 4) where every deep level j ≥ 2 (incl. bottom) is isolated at both c
  failInterior : Nat := 0    -- circuits (w ≥ 4) where every interior deep level is isolated at both c
  failInterior5 : Nat := 0   -- same, w ≥ 5
  stack2 : Nat := 0          -- circuits with ≥ 2 interior levels (1 ≤ j ≤ w-2) isolated (some c)
  isoInt1 : Nat := 0         -- isolated (j,c) instances with 1 ≤ j ≤ w-2
  maskGE : Nat := 0          -- of those: live cone readers all XOR-type with masks {±G_j, ±E_j}, both present
  minAbove : Nat := 1000     -- min over those instances and levels l < j of max_c exactLoss at l
  deriving Inhabited

def analyse (verbose : Bool) (w : Nat) (gs : List (Nat × Nat × Nat)) (s : IStat) : IO IStat := do
  let n := 2 * w
  let F := full n
  let inp := (List.range n).toArray.map (inputTable n)
  let T := evalC n gs
  assert! isSorter n w gs
  let G := gs.toArray
  let outs := (List.range w).map fun l => (sortOut n w 0 l, sortOut n w 1 l)
  let outLvl := fun (x : Nat) => (List.range w).filter fun l =>
    let (o0, o1) := outs[l]!; x == o0 || x == o1 || x == F ^^^ o0 || x == F ^^^ o1
  -- cone of other-level outputs: gates that are ancestors (or self) of an output gate of level ≠ j
  let mut s := { s with circuits := s.circuits + 1 }
  let mut niso := 0
  let mut isoJ : Array (Array Bool) := #[]
  let pre := fun (j k r : Nat) => keyVal j k r
  let R := 2 ^ n
  let mut lines : List String := []
  for j in [0:w] do
    -- ancestors of outputs of levels ≠ j
    let mut inCone : Array Bool := Array.replicate (n + G.size) false
    for k' in [0:G.size] do
      let k := G.size - 1 - k'
      let x := T[n + k]!
      if (outLvl x).any (· != j) then inCone := inCone.set! (n + k) true
      if inCone[n + k]! then
        inCone := inCone.set! G[k]!.1 true
        inCone := inCone.set! G[k]!.2.1 true
    let mut fl : Array Bool := #[]
    -- prefix comparison tables G_j = [A > B], E_j = [A ≠ B] on levels < j
    let Gt := (List.range R).foldl (fun t r => if pre j 0 r > pre j 1 r then t ||| (1 <<< r) else t) 0
    let Et := (List.range R).foldl (fun t r => if pre j 0 r != pre j 1 r then t ||| (1 <<< r) else t) 0
    for c in [false, true] do
      let pick := fun x => if c then x else F ^^^ x
      let M := pick inp[2*j]! &&& pick inp[2*j+1]!
      let dead := fun x => (x &&& M == 0) || (x &&& M == M)
      -- isolated iff no gate in the cone is dead (a dead gate with a path to an output lies in its cone)
      let deadInCone := (List.range G.size).filter fun k => inCone[n + k]! && dead T[n + k]!
      fl := fl.push deadInCone.isEmpty
      if deadInCone.isEmpty then
        niso := niso + 1
        if 2 ≤ j && j + 2 ≤ w then s := { s with isoInterior := s.isoInterior + 1 }
        if j + 1 == w && w ≥ 3 then s := { s with isoBottom := s.isoBottom + 1 }
        if j == 1 then s := { s with isoOne := s.isoOne + 1 }
        if j == 0 then s := { s with isoTop := s.isoTop + 1 }
        -- live readers in the cone and their masks
        let mut rs : List String := []
        for k in [0:G.size] do
          let (a, b, tt) := G[k]!
          if inCone[n + k]! then
            for (lit, other) in [(a, b), (b, a)] do
              if lit == 2*j || lit == 2*j+1 then
                let X := T[other]!
                let sp := suppL w inp X
                let pp := j ≥ 1 && sp.all (· < j) && !sp.isEmpty
                if pp then s := { s with masksPP := s.masksPP + 1 } else s := { s with masksOther := s.masksOther + 1 }
                let xorT := tt == 6 || tt == 9
                rs := rs ++ [s!"g{n+k}({if lit % 2 == 0 then "a" else "b"}{j}{if xorT then "^" else "&|"}X=node{other} L{sp}{if pp then " pp" else ""})"]
        if 1 ≤ j && j + 2 ≤ w then
          s := { s with isoInt1 := s.isoInt1 + 1 }
          let mut masks : List Nat := []
          let mut allX := true
          for k in [0:G.size] do
            let (a, b, tt) := G[k]!
            if inCone[n + k]! then
              for (lit, other) in [(a, b), (b, a)] do
                if lit == 2*j || lit == 2*j+1 then
                  masks := masks ++ [T[other]!]
                  if !(tt == 6 || tt == 9) then allX := false
          let isG := fun x => x == Gt || x == F ^^^ Gt
          let Lt := (List.range R).foldl (fun t r => if pre j 1 r > pre j 0 r then t ||| (1 <<< r) else t) 0
          let isG' := fun x => isG x || x == Lt || x == F ^^^ Lt
          let isE := fun x => x == Et || x == F ^^^ Et
          let ok := allX && !masks.isEmpty && masks.all (fun x => isG' x || isE x) && masks.any isG' && masks.any isE
          if ok then s := { s with maskGE := s.maskGE + 1 }
          for l in [0:j] do
            s := { s with minAbove := min s.minAbove (max (exactLoss n gs l false) (exactLoss n gs l true)) }
        lines := lines ++ [s!"  isolated j={j} c={c.toNat}: live cone readers {rs}"]
    isoJ := isoJ.push fl
  s := { s with circWithIso := s.circWithIso + (if niso > 0 then 1 else 0), maxIsoPerCirc := max s.maxIsoPerCirc niso }
  let both := fun (j : Nat) => isoJ[j]!.all id
  let some1 := fun (j : Nat) => isoJ[j]!.any id
  if w ≥ 4 && (List.range w).all (fun j => j < 2 || both j) then s := { s with failDeepAny := s.failDeepAny + 1 }
  if w ≥ 4 && (List.range w).all (fun j => j < 2 || j + 2 > w || both j) then s := { s with failInterior := s.failInterior + 1 }
  if w ≥ 5 && (List.range w).all (fun j => j < 2 || j + 2 > w || both j) then s := { s with failInterior5 := s.failInterior5 + 1 }
  if ((List.range w).filter (fun j => 1 ≤ j && j + 2 ≤ w && some1 j)).length ≥ 2 then s := { s with stack2 := s.stack2 + 1 }
  if verbose && !lines.isEmpty then
    IO.println s!" size {gs.length}: {niso} isolated (j,c)"
    for l in lines do IO.println l
  return s

def pr (label : String) (s : IStat) : IO Unit :=
  IO.println s!"SUMMARY {label}: circuits {s.circuits}, isolated interior deep (2≤j≤w-2) {s.isoInterior}, isolated bottom {s.isoBottom}, isolated j=1 {s.isoOne}, isolated j=0 {s.isoTop}, circuits with any isolated level {s.circWithIso}, max isolated (j,c) per circuit {s.maxIsoPerCirc}, cone-reader masks pure-prefix {s.masksPP} / other {s.masksOther}; w≥4 circuits with ALL deep levels (incl bottom) isolated at both c {s.failDeepAny}; with all interior deep isolated at both c {s.failInterior} (w≥5: {s.failInterior5}); circuits isolating ≥2 interior levels (j≥1) {s.stack2}; isolated interior (1≤j≤w-2) instances {s.isoInt1}, of which XOR masks exactly ±G_j,±E_j {s.maskGE}; min loss of a level above an isolated interior level {s.minAbove}"

public def main (args : List String) : IO Unit := do
  let mut tot : IStat := {}
  for m in [3:9] do
    for (nm, gs) in [("stdCirc", stdCirc m), ("chainCirc", chainCirc m)] do
      IO.println s!"{nm} {m}"
      let st ← analyse true m gs {}
      pr s!"{nm} {m}" st
      tot ← analyse false m gs tot
  for path in args do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let w ← IO.ofExcept (j.getObjValAs? Nat "w")
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    IO.println s!"{path} w={w}"
    let mut st : IStat := {}
    for c in cs do
      let gs := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
      st ← analyse (cs.size ≤ 5) w gs st
      tot ← analyse false w gs tot
    pr path st
  pr "TOTAL" tot
