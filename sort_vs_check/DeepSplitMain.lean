module

public import SortVsCheck.CircTest
public import SortVsCheck.LongCircs
public import Lean.Data.Json

/-! `lake exe deepsplit FILE…` (EXACT, all `2^(2w)` rows): DeepSix pieces B, C and the dichotomy on
two-key sorter circuits of width `w ≥ 4`, plus `stdCirc` / `chainCirc` for `w = 4 … 8`.

Gates are first reduced to classes (first gate of each non-trivial, non-literal full class, in order),
matching `der_exact_loss`. For a deep level `j ≥ 2` and value `c`, on the tie cube `a_j = b_j = c`,
gate `i` is lost iff its restriction is trivial or equals (up to complement) the restriction of an
earlier class (`lostGate`). Types (priority order) at level `j`: `out` (a level-`j` output),
`swap` (output ⊕ a level-`j` literal), `rd` (an operand is a level-`j` input), `pp` (pure prefix:
depends only on levels `< j`), `oth`. `P(j,c)`: some class depending on level `j` restricts to ± the
restriction of a pure-prefix-at-`j` class present. -/

open Lean SortVsCheck.CircTest

def depends (n : Nat) (inp : Array Nat) (x v : Nat) : Bool :=
  let V := inp[v]!
  (x &&& (full n ^^^ V)) != ((x &&& V) >>> (2 ^ v))

/-- Semantic level support as a bitmask over levels. -/
def supp (w : Nat) (inp : Array Nat) (x : Nat) : Nat :=
  (List.range w).foldl (fun s l =>
    if depends (2*w) inp x (2*l) || depends (2*w) inp x (2*l+1) then s ||| (1 <<< l) else s) 0

def lvls (w s : Nat) : List Nat := (List.range w).filter fun l => (s >>> l) % 2 == 1

structure Cls where
  idx : Nat      -- original gate index
  t : Nat        -- full table
  ops : Nat × Nat
  deriving Inhabited

def classesOf (n : Nat) (T : Array Nat) (gs : List (Nat × Nat × Nat)) : Array Cls := Id.run do
  let F := full n
  let nm := fun x => min x (F ^^^ x)
  let lits := (T.toList.take n).map nm
  let mut out : Array Cls := #[]
  let mut keys : Array Nat := #[]
  for (g, k) in gs.zipIdx do
    let x := T[n + k]!
    let v := nm x
    if v != 0 && !lits.contains v && !keys.contains v then
      out := out.push ⟨n + k, x, (g.1, g.2.1)⟩; keys := keys.push v
  return out

structure Stat where
  circuits : Nat := 0
  deepSix : Nat := 0          -- circuits with some deep (j,c) losing ≥ 6
  ties : Nat := 0
  five : Nat := 0             -- ties losing exactly 5
  fiveTyped : Nat := 0        -- of those, lost = 2 out + 2 rd + 1 swap
  six : Nat := 0              -- ties losing ≥ 6
  sixOth : Nat := 0           -- of those, a lost gate of type oth or pp
  sixOthPP : Nat := 0         -- of those, such a gate merges with a pp class or is trivial
  pAll : Nat := 0             -- circuits where P(j,c) holds at every deep (j,c)
  pSome : Nat := 0            -- circuits where P holds at some deep (j,c)
  sixImpP : Nat := 0          -- ties with loss ≥ 6 where P holds
  pImpSix : Nat := 0          -- ties where P holds and loss ≥ 6
  pTies : Nat := 0
  minPP : Nat := 1000         -- min over deep j of # pure-prefix classes at j that are not outputs
  deepSixP : Nat := 0         -- circuits with a deep (j,c) having loss ≥ 6 and P
  typed5 : Nat := 0           -- ties with ≥ 5 typed (out/swap/rd) lost gates
  carrier : Nat := 0          -- circuits with some deep tie losing an untyped (pp/oth) gate
  minTyped : Nat := 1000      -- min typed lost count over deep ties
  p2 : Nat := 0               -- circuits where some untyped lost gate depends on j and merges with a j-free class or is trivial

def analyse (verbose : Bool) (w : Nat) (gs : List (Nat × Nat × Nat)) (s : Stat) : IO Stat := do
  let n := 2 * w
  let F := full n
  let inp := (List.range n).toArray.map (inputTable n)
  let T := evalC n gs
  assert! isSorter n w gs
  let C := classesOf n T gs
  let outs := (List.range w).map fun l => (sortOut n w 0 l, sortOut n w 1 l)
  let isOutAt := fun (x l : Nat) => let (o0, o1) := outs[l]!; x == o0 || x == o1 || x == F ^^^ o0 || x == F ^^^ o1
  let isOut := fun x => (List.range w).any (isOutAt x)
  let sup := C.map fun c => supp w inp c.t
  let mut s := { s with circuits := s.circuits + 1 }
  let mut anyCar := false; let mut anyP2 := false
  let mut anySix := false; let mut allP := true; let mut someP := false; let mut sixP := false
  let mut lines : List String := []
  for j in [2:w] do
    let low := 2 ^ j - 1
    let pp := (List.range C.size).filter fun i => sup[i]! &&& low == sup[i]!
    let ppNonOut := pp.filter fun i => !isOut C[i]!.t
    s := { s with minPP := min s.minPP ppNonOut.length }
    for c in [false, true] do
      let pick := fun x => if c then x else F ^^^ x
      let M := pick inp[2*j]! &&& pick inp[2*j+1]!
      let r := fun x => min (x &&& M) ((F ^^^ x) &&& M)
      let litR := (T.toList.take n).map r
      let triv := fun x => r x == 0 || litR.contains (r x)
      let ty := fun (i : Nat) =>
        let x := C[i]!.t
        if isOutAt x j then "out"
        else if (List.range 2).any (fun k => isOutAt (x ^^^ inp[2*j+k]!) j) then "swap"
        else if [C[i]!.ops.1, C[i]!.ops.2].any (fun o => o == 2*j || o == 2*j+1) then "rd"
        else if pp.contains i then "pp" else "oth"
      let mut lost : List (Nat × String × String) := []
      for i in [0:C.size] do
        let x := C[i]!.t
        if triv x then lost := lost ++ [(i, ty i, "triv")]
        else match (List.range i).find? (fun l => !triv C[l]!.t && r C[l]!.t == r x) with
          | some l =>
            let tag := if pp.contains l then "/pp" else ""
            lost := lost ++ [(i, ty i, s!"=c{l}:{ty l}{tag}")]
          | none => pure ()
      let loss := lost.length
      let P := (List.range C.size).any fun g => (sup[g]! >>> j) % 2 == 1 &&
        pp.any fun h => r C[g]!.t == r C[h]!.t
      let tys := lost.map (·.2.1)
      let typed5 := loss == 5 && tys.count "out" == 2 && tys.count "rd" == 2 && tys.count "swap" == 1
      let oth := lost.filter fun (_, t, _) => t == "oth" || t == "pp"
      let othPP := oth.any fun (_, _, how) => how == "triv" || how.endsWith "/pp"
      let b := fun (p : Bool) => if p then 1 else 0
      s := { s with ties := s.ties + 1 }
      s := { s with five := s.five + b (loss == 5) }
      s := { s with fiveTyped := s.fiveTyped + b typed5 }
      s := { s with six := s.six + b (loss ≥ 6) }
      s := { s with sixOth := s.sixOth + b (loss ≥ 6 && !oth.isEmpty) }
      s := { s with sixOthPP := s.sixOthPP + b (loss ≥ 6 && othPP) }
      s := { s with sixImpP := s.sixImpP + b (loss ≥ 6 && P) }
      s := { s with pTies := s.pTies + b P }
      s := { s with pImpSix := s.pImpSix + b (P && loss ≥ 6) }
      let nTyped := (tys.filter fun t => t == "out" || t == "swap" || t == "rd").length
      s := { s with typed5 := s.typed5 + b (nTyped ≥ 5) }
      s := { s with minTyped := min s.minTyped nTyped }
      if !oth.isEmpty then anyCar := true
      if oth.any (fun (i, _, how) => (sup[i]! >>> j) % 2 == 1 &&
          (how == "triv" || (match (how.drop 2).toString.splitOn ":" with
            | l :: _ => match l.toNat? with
              | some l => (sup[l]! >>> j) % 2 == 0
              | none => false
            | [] => false))) then anyP2 := true
      if loss ≥ 6 then anySix := true
      if loss ≥ 6 && P then sixP := true
      if P then someP := true else allP := false
      let othStr := oth.map fun (i, t, how) => s!"c{i}:{t}:L{lvls w sup[i]!}:{how}"
      lines := lines ++ [s!"  j={j} c={c.toNat} loss={loss} types={tys} P={P} ppNonOut={ppNonOut.length} sixth={othStr}"]
  let b := fun (p : Bool) => if p then 1 else 0
  s := { s with deepSix := s.deepSix + b anySix }
  s := { s with pAll := s.pAll + b allP }
  s := { s with pSome := s.pSome + b someP }
  s := { s with deepSixP := s.deepSixP + b sixP }
  s := { s with carrier := s.carrier + b anyCar }
  s := { s with p2 := s.p2 + b anyP2 }
  if verbose then
    IO.println s!" circuit size {gs.length} classes {C.size}"
    for l in lines do IO.println l
  return s

def printStat (label : String) (s : Stat) : IO Unit :=
  IO.println s!"SUMMARY {label}: circuits {s.circuits}, DeepSix holds {s.deepSix}, deep ties {s.ties}, loss=5 {s.five} (typed 2out+2rd+1swap {s.fiveTyped}), loss>=6 {s.six} (with oth/pp lost gate {s.sixOth}; that gate triv or merges with pp {s.sixOthPP}; P holds {s.sixImpP}), P ties {s.pTies} (of which loss>=6 {s.pImpSix}), P at every deep tie {s.pAll}, P at some {s.pSome}, some tie with loss>=6 and P {s.deepSixP}, min #pp non-output classes {s.minPP}, ties with >=5 typed lost {s.typed5}, min typed lost {s.minTyped}, circuits with Carrier {s.carrier}, circuits with carrier merging into a j-free class or trivial {s.p2}"

public def main (args : List String) : IO Unit := do
  let mut tot : Stat := {}
  for m in [4:9] do
    for (nm, gs) in [("stdCirc", stdCirc m), ("chainCirc", chainCirc m)] do
      IO.println s!"{nm} {m}"
      let st ← analyse true m gs {}
      printStat s!"{nm} {m}" st
      tot ← analyse false m gs tot
  for path in args do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let w ← IO.ofExcept (j.getObjValAs? Nat "w")
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    IO.println s!"{path} w={w}"
    let mut st : Stat := {}
    for c in cs do
      let gs := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
      st ← analyse (cs.size ≤ 5) w gs st
      tot ← analyse false w gs tot
    printStat path st
  printStat "TOTAL" tot
