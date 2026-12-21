module

public import SortVsCheck.CircTest
public import Lean.Data.Json

/-! `lake exe blockmask FILE…` (EXACT). Masks under block ties of two adjacent levels `(j, j+1)`.

Gates are reduced to classes (first gate of each non-trivial, non-literal class). A *reader* of level
`L` is a class whose representative gate has an operand that is input `a_L` or `b_L`; its *mask* is
the other operand. Under the single tie at `L` (value `c_L`, cube `M_L`) a reader is *live* if not
constant on `M_L`, and *new* if moreover it is not lost (`lostGate` on `M_L`).

* `H_dep`: every live new reader of level `j+1` has a mask depending (semantically) on level `j`.
* `H_coll`: every live new reader of level `j+1` is lost under the block tie `(j, j+1)` (cube
  `M_j ∧ M_{j+1}`).
* Block loss split: typed (output, swap = output ⊕ literal, reader, of level `j` or `j+1`) vs untyped. -/

open Lean SortVsCheck.CircTest

def depV (n : Nat) (inp : Array Nat) (x v : Nat) : Bool :=
  let V := inp[v]!
  (x &&& (full n ^^^ V)) != ((x &&& V) >>> (2 ^ v))

structure BStat where
  circuits : Nat := 0
  blocks : Nat := 0
  liveNew : Nat := 0
  depFail : Nat := 0
  collFail : Nat := 0
  collFailDep : Nat := 0
  litMasks : Nat := 0
  hist : List ((Nat × Nat) × Nat) := []
  topBest : Nat := 1000      -- min over circuits of max over (c1,c2) loss of block (0,1)
  topTypedMin : Nat := 1000  -- min typed lost at the top block (best vector)
  topUntypedMin : Nat := 1000
  examples : List String := []
  live0 : Nat := 0
  hid0 : Nat := 0
  hidDep0 : Nat := 0
  hidColl0 : Nat := 0
  hidJ : Nat := 0
  hidDepJ : Nat := 0
  hidCollJ : Nat := 0
  hidBlockMin0 : Nat := 1000
  hidBlockMinJ : Nat := 1000
  dep0 : Nat := 0
  coll0 : Nat := 0
  superFail : Nat := 0       -- block ties with loss < L_j(c1) + L_{j+1}(c2)
  superFailTop : Nat := 0
  sumTopMin4 : Nat := 1000   -- w ≥ 4: min over circuits of max over vectors of L_0 + L_1
  sumTopMin3 : Nat := 1000
  superEx : List String := []

def analyse (verbose : Bool) (label : String) (w : Nat) (gs : List (Nat × Nat × Nat)) (s : BStat) :
    IO BStat := do
  let n := 2 * w
  let F := full n
  let inp := (List.range n).toArray.map (inputTable n)
  let T := evalC n gs
  assert! isSorter n w gs
  let nm := fun x => min x (F ^^^ x)
  let lits := (T.toList.take n).map nm
  -- classes
  let mut C : Array (Nat × Nat × Nat) := #[]   -- (table, op1, op2)
  let mut keys : Array Nat := #[]
  for (g, k) in gs.zipIdx do
    let x := T[n + k]!
    let v := nm x
    if v != 0 && !lits.contains v && !keys.contains v then
      C := C.push (x, g.1, g.2.1); keys := keys.push v
  let outs := (List.range w).map fun l => (sortOut n w 0 l, sortOut n w 1 l)
  let isOutAt := fun (x l : Nat) => let (o0, o1) := outs[l]!; x == o0 || x == o1 || x == F ^^^ o0 || x == F ^^^ o1
  let cube := fun (L : Nat) (c : Bool) => let pk := fun x => if c then x else F ^^^ x; pk inp[2*L]! &&& pk inp[2*L+1]!
  let lostOn := fun (M : Nat) =>
    let r := fun x => min (x &&& M) ((F ^^^ x) &&& M)
    let litR := (T.toList.take n).map r
    let triv := fun x => r x == 0 || litR.contains (r x)
    (List.range C.size).map fun i =>
      let x := C[i]!.1
      triv x || (List.range i).any (fun l => !triv C[l]!.1 && r C[l]!.1 == r x)
  let isReader := fun (i L : Nat) => let (_, a, b) := C[i]!; a == 2*L || a == 2*L+1 || b == 2*L || b == 2*L+1
  let maskOf := fun (i L : Nat) => let (_, a, b) := C[i]!; if a == 2*L || a == 2*L+1 then b else a
  let typedAt := fun (i L : Nat) =>
    let x := C[i]!.1
    isOutAt x L || (List.range 2).any (fun k => isOutAt (x ^^^ inp[2*L+k]!) L) || isReader i L
  let mut s := { s with circuits := s.circuits + 1 }
  let mut lines : List String := []
  let mut sumTop := 0
  let mut topBest := 0; let mut topTy := 0; let mut topUn := 0
  for j in [0:w-1] do
    for cv in [0:4] do
      let c1 := cv % 2 == 1; let c2 := cv / 2 == 1
      let Mj := cube j c1; let Mk := cube (j+1) c2; let Mb := Mj &&& Mk
      let lostB := lostOn Mb
      let Lj := ((lostOn Mj).filter id).length
      let Lk := ((lostOn Mk).filter id).length
      let lostK := lostOn Mk
      let loss := (lostB.filter id).length
      let ty := ((List.range C.size).filter fun i => lostB[i]! && (typedAt i j || typedAt i (j+1))).length
      s := { s with blocks := s.blocks + 1 }
      if loss < Lj + Lk then
        s := { s with superFail := s.superFail + 1 }
        if j == 0 then s := { s with superFailTop := s.superFailTop + 1 }
        if s.superEx.length < 6 then s := { s with superEx := s.superEx ++ [s!"{label} size {gs.length} block ({j},{j+1}) c=({c1.toNat},{c2.toNat}): block {loss} < {Lj} + {Lk}"] }
      if j == 0 then sumTop := max sumTop (Lj + Lk)
      if Lj == 5 && Lk == 5 then
        if j == 0 then s := { s with hidBlockMin0 := min s.hidBlockMin0 loss } else s := { s with hidBlockMinJ := min s.hidBlockMinJ loss }
      if j == 0 && loss > topBest then topBest := loss; topTy := ty; topUn := loss - ty
      let deadK := fun x => (x &&& Mk == 0) || (x &&& Mk == Mk)
      let mut rinfo : List String := []
      for i in [0:C.size] do
        if isReader i (j+1) && !deadK C[i]!.1 then
          let X := maskOf i (j+1)
          let dep := depV n inp T[X]! (2*j) || depV n inp T[X]! (2*j+1)
          -- the mask's class (if a gate class) and whether it survives the single tie / dies in the block
          let xi := (List.range C.size).find? fun l => nm C[l]!.1 == nm T[X]!
          match xi with
          | none =>
            rinfo := rinfo ++ [s!"c{i}:mask node{X}(literal/trivial){if dep then " dep" else ""}"]
            s := { s with litMasks := s.litMasks + 1 }
          | some l =>
            if !lostK[l]! then
              s := { s with liveNew := s.liveNew + 1 }
              if j == 0 then s := { s with live0 := s.live0 + 1 }
              if Lk == 5 then
                if j == 0 then
                  s := { s with hid0 := s.hid0 + 1 }
                  if !dep then s := { s with hidDep0 := s.hidDep0 + 1 }
                  if !lostB[l]! then s := { s with hidColl0 := s.hidColl0 + 1 }
                else
                  s := { s with hidJ := s.hidJ + 1 }
                  if !dep then s := { s with hidDepJ := s.hidDepJ + 1 }
                  if !lostB[l]! then s := { s with hidCollJ := s.hidCollJ + 1 }
              if j == 0 && !dep then s := { s with dep0 := s.dep0 + 1 }
              if j == 0 && !lostB[l]! then s := { s with coll0 := s.coll0 + 1 }
              if !dep then
                s := { s with depFail := s.depFail + 1 }
                if s.examples.length < 8 then
                  s := { s with examples := s.examples ++ [s!"{label} size {gs.length}: dep fail j={j} c=({c1.toNat},{c2.toNat}) reader c{i} mask c{l}"] }
              if !lostB[l]! then
                s := { s with collFail := s.collFail + 1 }
                if dep then s := { s with collFailDep := s.collFailDep + 1 }
                if s.examples.length < 8 then
                  s := { s with examples := s.examples ++ [s!"{label} size {gs.length}: coll fail j={j} c=({c1.toNat},{c2.toNat}) reader c{i} mask c{l} dep={dep}"] }
              rinfo := rinfo ++ [s!"c{i}:mask c{l}{if dep then " dep" else " NODEP"}{if lostB[l]! then " lostB" else " LIVE"}"]
      lines := lines ++ [s!"  block ({j},{j+1}) c=({c1.toNat},{c2.toNat}) loss={loss} typed={ty} untyped={loss - ty} masks of live level-{j+1} readers: {rinfo}"]
  s := { s with topBest := min s.topBest topBest }
  if w ≥ 4 then s := { s with sumTopMin4 := min s.sumTopMin4 sumTop } else s := { s with sumTopMin3 := min s.sumTopMin3 sumTop }
  s := { s with hist := if s.hist.any (·.1 == (topTy, topUn)) then s.hist.map (fun (k, v) => if k == (topTy, topUn) then (k, v + 1) else (k, v)) else s.hist ++ [((topTy, topUn), 1)] }
  s := { s with topTypedMin := min s.topTypedMin topTy }
  s := { s with topUntypedMin := min s.topUntypedMin topUn }
  if verbose then
    IO.println s!" size {gs.length}, classes {C.size}"
    for l in lines do IO.println l
  return s

def pr (label : String) (s : BStat) : IO Unit := do
  IO.println s!"SUMMARY {label}: circuits {s.circuits}, adjacent block ties {s.blocks}, live readers of level j+1 whose mask is a class surviving the single tie {s.liveNew} (literal masks {s.litMasks}), H_dep failures {s.depFail}, H_coll failures {s.collFail} (of which mask depends on level j: {s.collFailDep}), top-block (typed,untyped) at best vector histogram {s.hist}, HIDDEN (L_(j+1)=5): top block masks {s.hid0}, not dep on level 0 {s.hidDep0}, surviving block {s.hidColl0}; non-top blocks masks {s.hidJ}, not dep on level j {s.hidDepJ}, surviving block {s.hidCollJ}; both levels hidden (5,5): min block loss top {s.hidBlockMin0}, non-top {s.hidBlockMinJ}; TOP BLOCK: level-1 masks surviving single tie {s.live0}, H_dep failures {s.dep0}, H_coll failures {s.coll0}; superadditivity failures (block < L_j + L_j+1) {s.superFail} (top block {s.superFailTop}), min over circuits of best L_0 + L_1: w≥4 {s.sumTopMin4}, w=3 {s.sumTopMin3}, min best top-block loss {s.topBest} (typed {s.topTypedMin}, untyped {s.topUntypedMin} at that vector, minima taken separately)"
  for e in s.examples do IO.println s!"  example: {e}"
  for e in s.superEx do IO.println s!"  superadd fail: {e}"

public def main (args : List String) : IO Unit := do
  let mut tot : BStat := {}
  for path in args do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let w ← IO.ofExcept (j.getObjValAs? Nat "w")
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    IO.println s!"{path} w={w}"
    let mut st : BStat := {}
    for c in cs do
      let gs := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
      st ← analyse (cs.size ≤ 2) path w gs st
    tot := { tot with circuits := tot.circuits + st.circuits }
    tot := { tot with blocks := tot.blocks + st.blocks }
    tot := { tot with liveNew := tot.liveNew + st.liveNew }
    tot := { tot with depFail := tot.depFail + st.depFail }
    tot := { tot with collFail := tot.collFail + st.collFail }
    tot := { tot with collFailDep := tot.collFailDep + st.collFailDep }
    tot := { tot with superFail := tot.superFail + st.superFail }
    tot := { tot with live0 := tot.live0 + st.live0 }
    tot := { tot with hidBlockMin0 := min tot.hidBlockMin0 st.hidBlockMin0 }
    tot := { tot with hidBlockMinJ := min tot.hidBlockMinJ st.hidBlockMinJ }
    tot := { tot with hidCollJ := tot.hidCollJ + st.hidCollJ }
    tot := { tot with hidDepJ := tot.hidDepJ + st.hidDepJ }
    tot := { tot with hidJ := tot.hidJ + st.hidJ }
    tot := { tot with hidColl0 := tot.hidColl0 + st.hidColl0 }
    tot := { tot with hidDep0 := tot.hidDep0 + st.hidDep0 }
    tot := { tot with hid0 := tot.hid0 + st.hid0 }
    tot := { tot with dep0 := tot.dep0 + st.dep0 }
    tot := { tot with coll0 := tot.coll0 + st.coll0 }
    tot := { tot with superFailTop := tot.superFailTop + st.superFailTop }
    tot := { tot with sumTopMin4 := min tot.sumTopMin4 st.sumTopMin4 }
    tot := { tot with sumTopMin3 := min tot.sumTopMin3 st.sumTopMin3 }
    tot := { tot with superEx := (tot.superEx ++ st.superEx).take 8 }
    tot := { tot with litMasks := tot.litMasks + st.litMasks }
    for (k, v) in st.hist do
      tot := { tot with hist := if tot.hist.any (·.1 == k) then tot.hist.map (fun (k', v') => if k' == k then (k', v' + v) else (k', v')) else tot.hist ++ [(k, v)] }
    tot := { tot with topBest := min tot.topBest st.topBest }
    tot := { tot with topTypedMin := min tot.topTypedMin st.topTypedMin }
    tot := { tot with topUntypedMin := min tot.topUntypedMin st.topUntypedMin }
    tot := { tot with examples := (tot.examples ++ st.examples).take 12 }
    pr path st
  pr "TOTAL" tot
