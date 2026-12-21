module

public import SortVsCheck.CircTest
public import SortVsCheck.LongCircs

/-! `lake exe hidgen`: hidden-level designs (`hidCirc`) vs `stdCirc` and `chainCirc`, widths 4..8
EXACT (all rows): size, `N`, `6w − 4`, per-level single-tie loss (max over c), and the full chain of
successive top ties (greedy best value at each step) down to width 2 with its loss profile. -/

open SortVsCheck.CircTest

def cubeOf (n : Nat) (lv : List (Nat × Bool)) : Nat :=
  let F := full n
  lv.foldl (fun M (l, c) =>
    let pk := fun x => if c then x else F ^^^ x
    M &&& pk (inputTable n (2*l)) &&& pk (inputTable n (2*l+1))) F

def report (name : String) (w : Nat) (gs : List Gate) : IO Unit := do
  let n := 2 * w
  assert! isSorter n w gs
  let N := classesOn n gs (full n)
  let single := (List.range w).map fun j => max (exactLoss n gs j false) (exactLoss n gs j true)
  -- greedy chain of top ties: levels 0, 1, ..., w-3 (residual width 2)
  let mut fixed : List (Nat × Bool) := []
  let mut cur := N
  let mut prof : List Nat := []
  for l in [0:w-2] do
    let n0 := classesOn n gs (cubeOf n (fixed ++ [(l, false)]))
    let n1 := classesOn n gs (cubeOf n (fixed ++ [(l, true)]))
    let (c, nn) := if n0 ≤ n1 then (false, n0) else (true, n1)
    prof := prof ++ [cur - nn]; cur := nn; fixed := fixed ++ [(l, c)]
  let blk2 := (List.range (w - 1)).map fun j =>
    [false, true].foldl (fun m c0 => [false, true].foldl (fun m c1 =>
      max m (N - classesOn n gs (cubeOf n [(j, c0), (j+1, c1)]))) m) 0
  IO.println s!"{name} w={w}: size {gs.length}, N {N}, 6w-4 {6*w-4}, N-(6w-4) {(N : Int) - (6*w-4 : Int)}, single-tie loss per level {single}, best block-2 loss per adjacent block {blk2}, greedy top-chain profile {prof} (sum {prof.foldl (·+·) 0}, residual width-2 classes {cur})"

public def main (_ : List String) : IO Unit := do
  for w in [4:9] do
    let L := w - 1; let P := w - 2
    report "hid[bL,bP,aL]" w (hidCirc w [2*L+1, 2*P+1, 2*L])
    report "hid[bL,aL]" w (hidCirc w [2*L+1, 2*L])
    report "std" w (stdCirc w)
    report "chain" w (chainCirc w)
  for w in [9:17] do
    let L := w - 1; let P := w - 2
    IO.println s!"w={w}: sizes hid {(hidCirc w [2*L+1, 2*P+1, 2*L]).length}, std {(stdCirc w).length}, chain {(chainCirc w).length}, 6w-4 {6*w-4}"
