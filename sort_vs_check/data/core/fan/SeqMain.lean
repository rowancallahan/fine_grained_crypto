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
/-- for each (c0,c1): (N, lossA (level0 first), lossB(then level1), lossA' (level 1 first), lossB') -/
def seqStats (w : Nat) (inp : Array Nat) (gs : List Gate) (chk : Bool) : Option (Nat × List (Nat × Nat × Nat × Nat)) :=
  let n := 2 * w; let F := full n
  let T := evalWith inp F gs
  if chk && !isSorter w T F then none else
  let N := classesT n T F F
  some (N, [(false,false),(false,true),(true,false),(true,true)].map fun (c0, c1) =>
    let M0 := tie inp F 0 c0; let M1 := tie inp F 1 c1
    let n0 := classesT n T F M0; let n1 := classesT n T F M1; let n01 := classesT n T F (M0 &&& M1)
    (N - n0, n0 - n01, N - n1, n1 - n01))
def deepFive4 : List Gate := [(6, 7, 6), (0, 1, 2), (2, 3, 6), (0, 1, 14), (3, 10, 2), (10, 12, 6), (9, 13, 14), (1, 9, 4), (15, 0, 2), (16, 4, 6), (17, 5, 6), (10, 18, 6), (19, 17, 8), (6, 14, 6), (21, 18, 4), (22, 20, 6), (10, 23, 14), (14, 24, 2), (16, 25, 14), (18, 26, 4), (5, 27, 6), (26, 8, 2), (29, 6, 6), (27, 4, 6), (29, 7, 6), (26, 10, 8), (3, 33, 6), (10, 34, 6)]
def main (args : List String) : IO Unit := do
  let mut hist : Std.HashMap (Nat × Nat × Nat) Nat := {}   -- (w, l1, l2) level-0-first, all c
  let mut hist2 : Std.HashMap (Nat × Nat × Nat) Nat := {}  -- level-1-first
  let mut best : Std.HashMap (Nat × Nat) Nat := {}  -- (w, max_c sum) -> count
  let mut bestRed : Std.HashMap (Nat × Nat) Nat := {}  -- same but minus (gates - N) slack? (reduced only)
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
  let chkMax := 6
  for (name, w, gs) in all do
    if w < 3 then continue
    let n := 2 * w
    let inp := (List.range n).toArray.map (inputTable n)
    match seqStats w inp gs (w ≤ chkMax) with
    | none => IO.println s!"NOTSORTER {name}"
    | some (N, rows) =>
      let mx := rows.foldl (fun m (a, b, _, _) => max m (a + b)) 0
      let m1 := rows.foldl (fun m (a, _, _, _) => max m a) 0
      let m1' := rows.foldl (fun m (_, _, a, _) => max m a) 0
      IO.println s!"TOP w={w} red={N == gs.length} top={m1} lvl1={m1'} blk={mx}"
      best := best.insert (w, mx) (best.getD (w, mx) 0 + 1)
      if N == gs.length then bestRed := bestRed.insert (w, mx) (bestRed.getD (w, mx) 0 + 1)
      for (a, b, a', b') in rows do
        hist := hist.insert (w, a, b) (hist.getD (w, a, b) 0 + 1)
        hist2 := hist2.insert (w, a', b') (hist2.getD (w, a', b') 0 + 1)
      if mx ≤ 13 || rows.any (fun (a, b, a', b') => a + b ≤ 11 || a ≤ 5 || a' ≤ 5 || b ≤ 5 || b' ≤ 5) then
        IO.println s!"CIRC {name} w={w} gates={gs.length} N={N} max={mx} rows(c=00,01,10,11: l0first(l1,l2), l1first(l1,l2))={rows}"
  let srt := fun (h : Std.HashMap (Nat × Nat × Nat) Nat) => h.toList.toArray.qsort (fun a b => toString a.1 < toString b.1) |>.toList
  IO.println s!"HIST level0-then-level1 (w,loss1,loss2)->count: {srt hist}"
  IO.println s!"HIST level1-then-level0 (w,loss1,loss2)->count: {srt hist2}"
  IO.println s!"BEST (w, max_c blockloss)->#circuits: {best.toList.toArray.qsort (fun a b => toString a.1 < toString b.1) |>.toList}"
  IO.println s!"BEST reduced only: {bestRed.toList.toArray.qsort (fun a b => toString a.1 < toString b.1) |>.toList}"
