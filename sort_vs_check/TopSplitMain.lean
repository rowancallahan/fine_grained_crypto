module

public import SortVsCheck.CircTest
public import Lean.Data.Json

/-! `lake exe topsplit FILE…` (EXACT, all `2^(2w)` rows). Top block of `a ∈ {2, 3}` levels tied to a
vector `c ∈ {0,1}^a`. On classes (first gate of each non-trivial non-literal class):
* *dead*: constant on the block cube;
* *typed* (as `BlkTyped` in `TopBlock.lean`, for levels `< a`): ± a block output, a reader of a block
  input, or ± (block output ⊕ block literal);
* *frontier*: not dead, with an operand gate that is dead (lost and untyped by the frontier lemma).
Per circuit, the vector maximising `typedLost + frontier` (ties broken by loss); per file and in
total the minimum of `typedLost`, `frontier`, their sum and the loss at that vector, the circuits
attaining them, and the histogram of `(typedLost, frontier)`. -/

open Lean SortVsCheck.CircTest

structure TS where
  circuits : Nat := 0
  minT : Nat := 1000
  minF : Nat := 1000
  minSum : Nat := 1000
  minLoss : Nat := 1000
  argT : String := ""
  argF : String := ""
  argSum : String := ""
  hist : List ((Nat × Nat) × Nat) := []

def bump (h : List ((Nat × Nat) × Nat)) (k : Nat × Nat) : List ((Nat × Nat) × Nat) :=
  if h.any (·.1 == k) then h.map fun (k', v) => if k' == k then (k', v + 1) else (k', v) else h ++ [(k, 1)]

/-- `(typedLost, frontier, loss)` at the best vector. -/
def best (useDead : Bool) (w a : Nat) (gs : List (Nat × Nat × Nat)) : (Nat × Nat × Nat) × Nat := Id.run do
  let n := 2 * w
  let F := full n
  let inp := (List.range n).toArray.map (inputTable n)
  let T := evalC n gs
  let nm := fun x => min x (F ^^^ x)
  let lits := (T.toList.take n).map nm
  let mut C : Array (Nat × Nat × Nat) := #[]
  let mut keys : Array Nat := #[]
  for (g, k) in gs.zipIdx do
    let x := T[n + k]!
    let v := nm x
    if v != 0 && !lits.contains v && !keys.contains v then
      C := C.push (x, g.1, g.2.1); keys := keys.push v
  let outs := (List.range a).flatMap fun l => [sortOut n w 0 l, sortOut n w 1 l]
  let isOut := fun x => outs.any fun o => x == o || x == F ^^^ o
  let blkLits := (List.range (2 * a)).map fun v => inp[v]!
  let typed := fun (i : Nat) =>
    let (x, p, q) := C[i]!
    isOut x || p < 2 * a || q < 2 * a || blkLits.any (fun L => isOut (x ^^^ L))
  let mut bestv : Nat × Nat × Nat := (0, 0, 0)
  let mut dgBest := 0
  for cv in [0:2^a] do
    let mut M := F
    for l in [0:a] do
      let pk := fun x => if (cv >>> l) % 2 == 1 then x else F ^^^ x
      M := M &&& pk inp[2*l]! &&& pk inp[2*l+1]!
    let r := fun x => min (x &&& M) ((F ^^^ x) &&& M)
    let litR := (T.toList.take n).map r
    let triv := fun x => r x == 0 || litR.contains (r x)
    let dead := fun x => (x &&& M == 0) || (x &&& M == M)
    let lost := (List.range C.size).map fun i =>
      let x := C[i]!.1
      triv x || (List.range i).any (fun l => !triv C[l]!.1 && r C[l]!.1 == r x)
    let tl := ((List.range C.size).filter fun i => lost[i]! && (typed i || (useDead && dead C[i]!.1))).length
    let fr := ((List.range C.size).filter fun i =>
      let (x, p, q) := C[i]!
      !dead x && ((p ≥ n && dead T[p]!) || (q ≥ n && dead T[q]!))).length
    let loss := (lost.filter id).length
    -- degenerate: lost, not typed, not frontier, operands restrict to the same class up to complement
    let isFr := fun (i : Nat) => let (x, p, q) := C[i]!
      !dead x && ((p ≥ n && dead T[p]!) || (q ≥ n && dead T[q]!))
    let dg := ((List.range C.size).filter fun i =>
      let (_, p, q) := C[i]!
      lost[i]! && !typed i && !isFr i && r T[p]! == r T[q]!).length
    if tl + fr > bestv.1 + bestv.2.1 || (tl + fr == bestv.1 + bestv.2.1 && loss > bestv.2.2) then
      bestv := (tl, fr, loss)
      dgBest := dg
  return (bestv, dgBest)

public def main (args0 : List String) : IO Unit := do
  let useDead := args0.contains "-dead"
  let args := args0.filter (· != "-dead")
  IO.println s!"typed column = {if useDead then "lost ∧ (typed ∨ dead)" else "lost ∧ typed"}"
  for a in [2, 3] do
    let mut tot : TS := {}
    for path in args do
      let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
      let w ← IO.ofExcept (j.getObjValAs? Nat "w")
      if w > a then
        let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
        let mut st : TS := {}
        for (c, ci) in cs.toList.zipIdx do
          let gs := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
          assert! isSorter (2 * w) w gs
          let ((tl, fr, loss), dg) := best useDead w a gs
          if w ≥ a + 2 && tl + fr < 6 * a then IO.println s!"  short a={a} {path}#{ci} w={w} size {gs.length}: typedLost {tl} frontier {fr} degenerate {dg} other {loss - tl - fr - dg} loss {loss}"
          let tag := s!"{path}#{ci} (w={w}, size {gs.length}, loss {loss})"
          st := { st with circuits := st.circuits + 1 }
          if tl < st.minT then st := { st with minT := tl, argT := tag }
          if fr < st.minF then st := { st with minF := fr, argF := tag }
          if tl + fr < st.minSum then st := { st with minSum := tl + fr, argSum := tag }
          st := { st with minLoss := min st.minLoss loss }
          st := { st with hist := bump st.hist (tl, fr) }
        IO.println s!"a={a} {path}: circuits {st.circuits}, min typedLost {st.minT}, min frontier {st.minF}, min sum {st.minSum}, min loss {st.minLoss}"
        tot := { tot with circuits := tot.circuits + st.circuits }
        if st.minT < tot.minT then tot := { tot with minT := st.minT, argT := st.argT }
        if st.minF < tot.minF then tot := { tot with minF := st.minF, argF := st.argF }
        if st.minSum < tot.minSum then tot := { tot with minSum := st.minSum, argSum := st.argSum }
        tot := { tot with minLoss := min tot.minLoss st.minLoss }
        for (k, v) in st.hist do
          for _ in [0:v] do tot := { tot with hist := bump tot.hist k }
    IO.println s!"TOTAL a={a}: circuits {tot.circuits}, min typedLost {tot.minT} at {tot.argT}; min frontier {tot.minF} at {tot.argF}; min typedLost+frontier {tot.minSum} at {tot.argSum}; min loss {tot.minLoss}"
    IO.println s!"HIST a={a} (typedLost, frontier) -> circuits: {tot.hist.mergeSort (fun x y => decide (x.1.1 < y.1.1 ∨ (x.1.1 = y.1.1 ∧ x.1.2 ≤ y.1.2)))}"
