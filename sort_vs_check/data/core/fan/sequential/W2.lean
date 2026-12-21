import Lean.Data.Json
open Lean
abbrev Gate := Nat × Nat × Nat
def full (n : Nat) : Nat := 2 ^ (2 ^ n) - 1
/-- input table: bit r set iff bit i of r set. Built by doubling. -/
def inputTable (n i : Nat) : Nat :=
  let blk := 2 ^ (2 ^ i)            -- block of 2^i zeros then 2^i ones, period 2^(i+1)
  let unit := (blk - 1) <<< (2 ^ i)
  (List.range (2 ^ (n - i - 1))).foldl (fun t k => t ||| (unit <<< (k * 2 ^ (i + 1)))) 0
def evalWith (inp : Array Nat) (F : Nat) (gs : List Gate) : Array Nat :=
  gs.foldl (fun T (a, b, tt) =>
    let x := T[a]!; let y := T[b]!; let nx := F ^^^ x; let ny := F ^^^ y
    T.push ((if (tt >>> 1) % 2 = 1 then nx &&& y else 0) ||| (if (tt >>> 2) % 2 = 1 then x &&& ny else 0) |||
      (if (tt >>> 3) % 2 = 1 then x &&& y else 0) ||| (if tt % 2 = 1 then nx &&& ny else 0))) inp
def classesT (n : Nat) (T : Array Nat) (F M : Nat) : Nat :=
  let K := T.toList.map fun x => min (x &&& M) ((F ^^^ x) &&& M)
  ((K.drop n).filter fun x => x != 0 && !(K.take n).contains x).eraseDups.length
def keyVal (w k r : Nat) : Nat := (List.range w).foldl (fun v l => v * 2 + (r >>> (2 * l + k)) % 2) 0
def isSorter (w : Nat) (T : Array Nat) (F : Nat) : Bool :=
  let n := 2 * w
  -- check each gate table candidate on all rows is expensive; do semantic check per output via rows
  (List.range w).all fun l => [0, 1].all fun k =>
    let o := (List.range (2 ^ n)).foldl (fun t r =>
      let a := keyVal w 0 r; let b := keyVal w 1 r
      let v := if k = 0 then min a b else max a b
      if (v >>> (w - 1 - l)) % 2 = 1 then t ||| (1 <<< r) else t) 0
    (T.toList.drop n).any fun t => t == o || t == (F ^^^ o)
def tie (inp : Array Nat) (F : Nat) (l : Nat) (c : Bool) : Nat :=
  let pick := fun x => if c then x else F ^^^ x
  pick inp[2*l]! &&& pick inp[2*l+1]!

def main (args : List String) : IO Unit := do
  let mut H : Std.HashMap (Nat × Nat) Nat := {}
  for path in args do
    match Json.parse (← IO.FS.readFile path) with
    | .error _ => pure ()
    | .ok j =>
      match j.getObjValAs? Nat "w", j.getObjValAs? (Array (Array (Array Nat))) "circuits" with
      | .ok w, .ok cs =>
        if w != 2 then continue
        let inp := (List.range 4).toArray.map (inputTable 4)
        let F := full 4
        for c in cs do
          let gs := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
          let T := evalWith inp F gs
          if !isSorter 2 T F then IO.println "NOTSORTER"; continue
          let N := classesT 4 T F F
          let a := N - classesT 4 T F (tie inp F 0 false); let b := N - classesT 4 T F (tie inp F 0 true)
          H := H.insert (min a b, max a b) (H.getD (min a b, max a b) 0 + 1)
      | _, _ => pure ()
  IO.println s!"w=2 top tie (min_c, max_c) loss -> count: {H.toList}"
