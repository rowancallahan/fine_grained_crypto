module

public import SortVsCheck.CircTest
public import Lean.Data.Json
public import SortVsCheck.LongCircs

/-! `lake exe blocklossall FILE…`: EXACT (all `2^(2w)` rows) block-tie loss for a block of `a ∈ {2,3}`
consecutive pairs `j … j+a−1` (`a < w`), every start `j` and every tie vector `c ∈ {0,1}^a`
(`a_l = b_l = c_l` on the block). Per circuit: `best` = max over (j, c) (what a tie-witness for
`BlockSix a` can get), `top` = max over c at `j = 0`, `worst` = min over (j, c). Per file and `a`:
minimum over circuits of each. Also runs `stdCirc` / `chainCirc` for `m = 3 … 8`. -/

open Lean SortVsCheck.CircTest

/-- Non-trivial classes on rows `M`, tables `T` (inputs first). -/
def classesT (n : Nat) (T : Array Nat) (F M : Nat) : Nat :=
  let K := T.toList.map fun x => min (x &&& M) ((F ^^^ x) &&& M)
  ((K.drop n).filter fun x => x != 0 && !(K.take n).contains x).eraseDups.length

def evalWith (inp : Array Nat) (F : Nat) (gs : List Gate) : Array Nat :=
  gs.foldl (fun T (a, b, tt) =>
    let x := T[a]!; let y := T[b]!; let nx := F ^^^ x; let ny := F ^^^ y
    T.push ((if (tt >>> 1) % 2 = 1 then nx &&& y else 0) ||| (if (tt >>> 2) % 2 = 1 then x &&& ny else 0) |||
      (if (tt >>> 3) % 2 = 1 then x &&& y else 0) ||| (if tt % 2 = 1 then nx &&& ny else 0))) inp

/-- `(best, top, worst)` block loss for block length `a`. -/
def blockStats (w : Nat) (inp : Array Nat) (gs : List Gate) (a : Nat) : Nat × Nat × Nat := Id.run do
  let n := 2 * w
  let F := full n
  let T := evalWith inp F gs
  let N := classesT n T F F
  let mut best := 0; let mut top := 0; let mut worst := 1000000
  for j in [0:w-a+1] do
    for cv in [0:2^a] do
      let mut M := F
      for i in [0:a] do
        let l := j + i
        let c := (cv >>> i) % 2 == 1
        let pick := fun x => if c then x else F ^^^ x
        M := M &&& pick inp[2*l]! &&& pick inp[2*l+1]!
      let L := N - classesT n T F M
      best := max best L; worst := min worst L
      if j == 0 then top := max top L
  return (best, top, worst)

def report (label : String) (w : Nat) (cs : List (List Gate)) : IO Unit := do
  let n := 2 * w
  let inp := (List.range n).toArray.map (inputTable n)
  for a in [2, 3] do
    if a < w then
      let mut mb := 1000000; let mut mt := 1000000; let mut mw := 1000000; let mut arg := 0
      for gs in cs do
        assert! isSorter n w gs
        let (b, t, wo) := blockStats w inp gs a
        if b < mb then mb := b; arg := gs.length
        mt := min mt t; mw := min mw wo
      IO.println s!"{label}: w={w} circuits={cs.length} a={a}: min best={mb} (size {arg}, per bit {(mb*100/a).toFloat/100}), min top={mt}, min worst={mw}"

public def main (args : List String) : IO Unit := do
  for m in [3:9] do
    report s!"stdCirc {m}" m [stdCirc m]
    report s!"chainCirc {m}" m [chainCirc m]
  for path in args do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let w ← IO.ofExcept (j.getObjValAs? Nat "w")
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    report path w (cs.toList.map fun c => c.toList.map fun g => (g[0]!, g[1]!, g[2]!))
