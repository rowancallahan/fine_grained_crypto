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
def deepFive4 : List Gate := [(6, 7, 6), (0, 1, 2), (2, 3, 6), (0, 1, 14), (3, 10, 2), (10, 12, 6), (9, 13, 14), (1, 9, 4), (15, 0, 2), (16, 4, 6), (17, 5, 6), (10, 18, 6), (19, 17, 8), (6, 14, 6), (21, 18, 4), (22, 20, 6), (10, 23, 14), (14, 24, 2), (16, 25, 14), (18, 26, 4), (5, 27, 6), (26, 8, 2), (29, 6, 6), (27, 4, 6), (29, 7, 6), (26, 10, 8), (3, 33, 6), (10, 34, 6)]

def outTab (w k l : Nat) : Nat :=
  let n := 2 * w
  (List.range (2 ^ n)).foldl (fun t r =>
      let a := keyVal w 0 r; let b := keyVal w 1 r
      let v := if k = 0 then min a b else max a b
      if (v >>> (w - 1 - l)) % 2 = 1 then t ||| (1 <<< r) else t) 0
def nk (F M x : Nat) : Nat := min (x &&& M) ((F ^^^ x) &&& M)
/-- lost gates (indices into gs) under mask M among `alive`, with kinds; returns (survivors, kinds) -/
def tieStep (n : Nat) (T : Array Nat) (gs : Array Gate) (F M l : Nat) (outs : List Nat) (alive : List Nat) :
    List Nat × List String := Id.run do
  let inK := (List.range n).map fun i => nk F M T[i]!
  let mut seen : List Nat := []
  let mut surv : List Nat := []
  let mut kinds : List String := []
  for i in alive do
    let x := T[n + i]!
    let k := nk F M x
    if k == 0 || inK.contains k || seen.contains k then
      let (a, b, _) := gs[i]!
      let isLit := fun (p : Nat) => p == 2 * l || p == 2 * l + 1
      let cst := fun (p : Nat) => nk F M T[p]! == 0
      let kd :=
        if outs.any (fun o => nk F F o == nk F F x) then "out"
        else if outs.any (fun o => [2*l, 2*l+1].any fun p => nk F F (o ^^^ T[p]!) == nk F F x) then "swap"
        else if isLit a || isLit b then "rd"
        else if cst a || cst b then "cs"
        else if nk F M T[a]! == nk F M T[b]! then "eq"
        else if k == 0 || inK.contains k then "triv" else "nl"
      kinds := kd :: kinds
    else
      seen := k :: seen; surv := i :: surv
  return (surv.reverse, kinds)
def sig (ks : List String) : String :=
  ["out", "swap", "rd", "cs", "eq", "triv", "nl"].foldl (fun s k => s ++ s!"{k}{ks.count k} ") ""
def main (args : List String) : IO Unit := do
  let mut all : List (String × Nat × List Gate) := [("deepFive4", 4, deepFive4)]
  for path in args do
    match Json.parse (← IO.FS.readFile path) with
    | .error _ => pure ()
    | .ok j =>
      match j.getObjValAs? Nat "w", j.getObjValAs? (Array (Array (Array Nat))) "circuits" with
      | .ok w, .ok cs =>
        let mut i := 0
        for c in cs do
          all := (s!"{path}#{i}", w, c.toList.map fun g => (g[0]!, g[1]!, g[2]!)) :: all
          i := i + 1
      | _, _ => pure ()
  let mut H : Std.HashMap String Nat := {}
  for (_, w, gs) in all do
    if w < 3 || w > 6 then continue
    let n := 2 * w; let F := full n
    let inp := (List.range n).toArray.map (inputTable n)
    let T := evalWith inp F gs
    if classesT n T F F != gs.length then continue
    let o0 := [outTab w 0 0, outTab w 1 0]; let o1 := [outTab w 0 1, outTab w 1 1]
    let ga := gs.toArray
    let allI := List.range gs.length
    for (c0, c1) in [(false,false),(false,true),(true,false),(true,true)] do
      let M0 := tie inp F 0 c0; let M1 := tie inp F 1 c1
      let (s1, k1) := tieStep n T ga F M0 0 o0 allI
      let (_, k2) := tieStep n T ga F (M0 &&& M1) 1 o1 s1
      let (t1, j1) := tieStep n T ga F M1 1 o1 allI
      let (_, j2) := tieStep n T ga F (M0 &&& M1) 0 o0 t1
      if k1.length ≤ 7 then
        let key := s!"TOPFIRST w={w} K={k1.length} | {sig k1}| K2={k2.length} | {sig k2}"
        H := H.insert key (H.getD key 0 + 1)
      if j1.length ≤ 7 then
        let key := s!"MIDFIRST w={w} K={j1.length} | {sig j1}| K2={j2.length} | {sig j2}"
        H := H.insert key (H.getD key 0 + 1)
  for (k, v) in H.toList do IO.println s!"{v}\t{k}"
