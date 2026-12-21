import SortVsCheck.CircTest
import SortVsCheck.LongCircs
import Lean.Data.Json
open Lean SortVsCheck.CircTest

/-- per tie vector: (loss, typed, frontier, dead, becomesLiteral(live, nonconst), dup) ; typed is c-independent -/
def stats (w : Nat) (gs : List (Nat × Nat × Nat)) : List (List Nat) := Id.run do
  let n := 2 * w
  let F := full n
  let inp := (List.range n).toArray.map (inputTable n)
  let T := evalC n gs
  let G := gs.toArray
  let canon := fun x => min x (F ^^^ x)
  let triv := fun x => x == 0 || x == F || inp.any (fun v => canon v == canon x)
  let mut first : Array Bool := #[]
  let mut seen : Array Nat := #[]
  for k in [0:G.size] do
    let x := canon T[n+k]!
    if triv x || seen.contains x then first := first.push false
    else first := first.push true; seen := seen.push x
  let outs := [0,1].flatMap fun l => [0,1].map fun r => sortOut n w r l
  let swaps := outs.flatMap fun o => (List.range 4).map fun i => canon (o ^^^ inp[i]!)
  let typedOut := fun (k : Nat) => outs.any fun o => canon o == canon T[n+k]!
  let typedSw := fun (k : Nat) => swaps.contains (canon T[n+k]!)
  let typedRd := fun (k : Nat) => G[k]!.1 < 4 || G[k]!.2.1 < 4
  let mut res := []
  for cv in [0:4] do
    let mut M := F
    for l in [0:2] do
      let c := (cv >>> l) % 2 == 1
      let pick := fun x => if c then x else F ^^^ x
      M := M &&& pick inp[2*l]! &&& pick inp[2*l+1]!
    let dead := fun x => constOn M x
    let cm := fun x => min (x &&& M) ((F ^^^ x) &&& M)
    let mut d := 0; let mut fr := 0; let mut ty := 0; let mut lit := 0; let mut dup := 0
    let mut nO := 0; let mut nS := 0; let mut nR := 0
    let mut live : Array Nat := #[]
    let inpc := inp.map cm
    for k in [0:G.size] do
      if first[k]! then
        let (a, b, _) := G[k]!
        let x := T[n+k]!
        let dg := fun i => i ≥ n && dead T[i]!
        let t := typedOut k || typedSw k || typedRd k
        if t then ty := ty + 1
        if typedOut k then nO := nO + 1 else if typedRd k then nR := nR + 1 else if typedSw k then nS := nS + 1
        if !dead x && (dg a || dg b) then fr := fr + 1
        let y := cm x
        if y == 0 then d := d + 1
        else if inpc.contains y then lit := lit + 1
        else if live.contains y then dup := dup + 1
        else live := live.push y
    res := res ++ [[seen.size - live.size, ty, fr, d, lit, dup, nO, nR, nS]]
  return res

def report (label : String) (w : Nat) (cs : List (List (Nat × Nat × Nat))) : IO Unit := do
  let mut minTF := 1000; let mut minL := 1000; let mut minT := 1000; let mut minD := 1000
  let mut cnt := 0
  for gs in cs do
    if !isSorter (2*w) w gs then IO.println s!"{label}: NOT SORTER"; continue
    let st := stats w gs
    let mtf : Nat := st.foldl (fun m r => max m (r[1]! + r[2]!)) 0
    let ml : Nat := st.foldl (fun m r => max m r[0]!) 0
    let mt : Nat := st.foldl (fun m r => max m r[1]!) 0
    let md : Nat := st.foldl (fun m r => max m r[3]!) 0
    if mtf < 12 then
      cnt := cnt + 1
      if cnt ≤ 2 then IO.println s!"  LOW {label} size {gs.length}: {st}\n   {gs}"
    minTF := min minTF mtf; minL := min minL ml; minT := min minT mt; minD := min minD md
  IO.println s!"{label}: w={w} n={cs.length} min(max_c typed+frontier)={minTF} min typed={minT} min(max_c dead)={minD} min(max_c loss)={minL} circuits with typed+frontier<12: {cnt}"

def main (args : List String) : IO Unit := do
  for m in [3:7] do
    report s!"stdCirc {m}" m [stdCirc m]
    report s!"chainCirc {m}" m [chainCirc m]
  for path in args do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let w ← IO.ofExcept (j.getObjValAs? Nat "w")
    if w < 3 || w > 6 then continue
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    report path w (cs.toList.map fun c => c.toList.map fun g => (g[0]!, g[1]!, g[2]!))
