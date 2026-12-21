module

public import SortVsCheck.CircTest
public import Lean.Data.Json

/-! `lake exe seq3 FILE…` (EXACT). Top block of three levels as sequences of ties (losses add
exactly: block loss = N − classes on the joint cube).

* top-first: `K0(c0)` = top-tie loss, `B(c0)` = best (over `c1, c2`) block-2 loss of the residual;
  `TopSeq3 K` needs `K0 + B ≥ 18` whenever `K0 = K`.
* block-first: `K(c0,c1)` = block-2 loss, `R(c0,c1)` = best (over `c2`) residual top-tie loss;
  `BlkSeq3 K` needs `K + R ≥ 18` for every `(c0,c1)` with block loss exactly `K`. -/

open Lean SortVsCheck.CircTest

def cubeOf (n : Nat) (lv : List (Nat × Bool)) : Nat :=
  let F := full n
  lv.foldl (fun M (l, c) =>
    let a := inputTable n (2*l); let b := inputTable n (2*l+1)
    let pk := fun x => if c then x else F ^^^ x
    M &&& pk a &&& pk b) F

structure S3 where
  circuits : Nat := 0
  best3 : Nat := 1000
  topCases : List ((Nat × Bool) × Nat) := []   -- (K0, K0+B ≥ 18) counts, c0 = false
  topCasesAny : List ((Nat × Bool) × Nat) := []  -- best c0 among those with K0 ≥ 5
  blkCases : List ((Nat × Bool) × Nat) := []   -- (K, K+R ≥ 18) over all (c0,c1)
  failT : List String := []
  failB : List String := []

def bump (h : List ((Nat × Bool) × Nat)) (k : Nat × Bool) : List ((Nat × Bool) × Nat) :=
  if h.any (·.1 == k) then h.map fun (k', v) => if k' == k then (k', v + 1) else (k', v) else h ++ [(k, 1)]

def analyse (tag : String) (w : Nat) (gs : List (Nat × Nat × Nat)) (s : S3) : S3 := Id.run do
  let n := 2 * w
  let F := full n
  let N := classesOn n gs F
  let cl := fun (lv : List (Nat × Bool)) => classesOn n gs (cubeOf n lv)
  let bs := [false, true]
  let mut s := { s with circuits := s.circuits + 1 }
  let mut best3 := 0
  for c0 in bs do for c1 in bs do for c2 in bs do
    best3 := max best3 (N - cl [(0, c0), (1, c1), (2, c2)])
  s := { s with best3 := min s.best3 best3 }
  -- top first
  let mut bestAny : Option (Nat × Nat) := none
  for c0 in bs do
    let n0 := cl [(0, c0)]
    let K0 := N - n0
    let mut B := 0
    for c1 in bs do for c2 in bs do
      B := max B (n0 - cl [(0, c0), (1, c1), (2, c2)])
    if !c0 then
      s := { s with topCases := bump s.topCases (K0, K0 + B ≥ 18) }
      if K0 + B < 18 && s.failT.length < 6 then s := { s with failT := s.failT ++ [s!"{tag}: c0=0 K0={K0} B={B}"] }
    if K0 ≥ 5 then
      bestAny := match bestAny with
        | none => some (K0, B)
        | some (k, b) => if K0 + B > k + b then some (K0, B) else some (k, b)
  match bestAny with
  | some (k, b) => s := { s with topCasesAny := bump s.topCasesAny (k, k + b ≥ 18) }
  | none => pure ()
  -- block first
  for c0 in bs do for c1 in bs do
    let n01 := cl [(0, c0), (1, c1)]
    let K := N - n01
    let mut R := 0
    for c2 in bs do R := max R (n01 - cl [(0, c0), (1, c1), (2, c2)])
    s := { s with blkCases := bump s.blkCases (K, K + R ≥ 18) }
    if K + R < 18 && K ≥ 12 && s.failB.length < 6 then s := { s with failB := s.failB ++ [s!"{tag}: c=({c0.toNat},{c1.toNat}) K={K} R={R}"] }
  return s

public def main (args : List String) : IO Unit := do
  let mut tot : S3 := {}
  for path in args do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let w ← IO.ofExcept (j.getObjValAs? Nat "w")
    if w ≥ 4 then
      let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
      for (c, ci) in cs.toList.zipIdx do
        let gs := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
        assert! isSorter (2 * w) w gs
        tot := analyse s!"{path}#{ci} (w={w}, size {gs.length})" w gs tot
  let srt := fun (h : List ((Nat × Bool) × Nat)) => h.mergeSort (fun x y => decide (x.1.1 ≤ y.1.1))
  IO.println s!"circuits {tot.circuits} (w ≥ 4), min best block-3 loss {tot.best3}"
  IO.println s!"top-first, c0 = 0: (K0, K0+B ≥ 18) -> circuits {srt tot.topCases}"
  IO.println s!"top-first, best c0 with K0 ≥ 5: (K0, ok) -> circuits {srt tot.topCasesAny}"
  IO.println s!"block-first, all (c0,c1): (K, K+R ≥ 18) -> vectors {srt tot.blkCases}"
  for f in tot.failT do IO.println s!"  top-first fail: {f}"
  for f in tot.failB do IO.println s!"  block-first fail (K ≥ 12): {f}"
