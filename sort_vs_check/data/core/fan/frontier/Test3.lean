import SortVsCheck.CircTest
import SortVsCheck.LongCircs
import Lean.Data.Json
open Lean SortVsCheck.CircTest

/-- per tie vector: (loss, dead, frontier(dead gate input, live), liveReaders(block literal input, live, not frontier)) -/
def stats (w : Nat) (gs : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat × Nat × Nat) := Id.run do
  let n := 2 * w
  let F := full n
  let inp := (List.range n).toArray.map (inputTable n)
  let T := evalC n gs
  let G := gs.toArray
  let canon := fun x => min x (F ^^^ x)
  let triv := fun x => x == 0 || x == F || inp.any (fun v => canon v == canon x)
  -- first occurrences of nontrivial classes
  let mut first : Array Bool := #[]
  let mut seen : Array Nat := #[]
  for k in [0:G.size] do
    let x := canon T[n+k]!
    if triv x || seen.contains x then first := first.push false
    else first := first.push true; seen := seen.push x
  let mut res := []
  for cv in [0:4] do
    let mut M := F
    for l in [0:2] do
      let c := (cv >>> l) % 2 == 1
      let pick := fun x => if c then x else F ^^^ x
      M := M &&& pick inp[2*l]! &&& pick inp[2*l+1]!
    let dead := fun x => constOn M x
    let cm := fun x => min (x &&& M) ((F ^^^ x) &&& M)
    let mut d := 0; let mut fr := 0; let mut lr := 0
    let mut live : Array Nat := #[]
    let inpc := inp.map cm
    for k in [0:G.size] do
      if first[k]! then
        let (a, b, _) := G[k]!
        let x := T[n+k]!
        if dead x then d := d + 1
        else
          let dg := fun i => i ≥ n && dead T[i]!
          let dl := fun i => i < 4
          if dg a || dg b then fr := fr + 1
          else if dl a || dl b then lr := lr + 1
        let y := cm x
        if !(y == 0 || inpc.contains y || live.contains y) then live := live.push y
    res := res ++ [(seen.size - live.size, d, fr, lr, seen.size)]
  return res

def report (label : String) (w : Nat) (cs : List (List (Nat × Nat × Nat))) : IO Unit := do
  let mut minF := 1000; let mut minS := 1000; let mut minL := 1000; let mut minGap := 1000; let mut minDF := 1000
  let mut cnt0 := 0
  for gs in cs do
    if !isSorter (2*w) w gs then IO.println s!"{label}: NOT SORTER"; continue
    let st := stats w gs
    let mf : Nat := st.foldl (fun m (_, _, f, _, _) => max m f) 0
    let ms : Nat := st.foldl (fun m (_, d, f, r, _) => max m (d + f + r)) 0
    let ml : Nat := st.foldl (fun m (l, _, _, _, _) => max m l) 0
    let mdf : Nat := st.foldl (fun m (_, d, f, _, _) => max m (d + f)) 0
    let gap : Nat := st.foldl (fun m (l, d, f, r, _) => min m (l - (d + f + r))) 1000
    if ms < 12 then
      cnt0 := cnt0 + 1
      if cnt0 ≤ 3 then IO.println s!"  LOWDB {label} size {gs.length}: {st} {gs}"
    minF := min minF mf; minS := min minS ms; minL := min minL ml; minGap := min minGap gap; minDF := min minDF mdf
  IO.println s!"{label}: w={w} n={cs.length} min(max_c frontier)={minF} min(max_c dead+frontier)={minDF} min(max_c dead+fr+liveReaders)={minS} min(max_c loss)={minL} circuits with max_c(dead+boundary)<12: {cnt0}"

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
