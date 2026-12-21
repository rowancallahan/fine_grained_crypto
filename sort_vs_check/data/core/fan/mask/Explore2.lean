import Lean.Data.Json
open Lean
/-! Exploration (EXACT tables). `lake env lean --run Explore.lean FILES`.
Classes = first gate of each non-trivial class. Hidden level 1 at c1: level-1 tie loses exactly 5. -/
abbrev Gate := Nat × Nat × Nat
def full (n : Nat) : Nat := 2 ^ (2 ^ n) - 1
def inputTable (n i : Nat) : Nat :=
  let blk := 2 ^ (2 ^ i)
  let unit := (blk - 1) <<< (2 ^ i)
  (List.range (2 ^ (n - i - 1))).foldl (fun t k => t ||| (unit <<< (k * 2 ^ (i + 1)))) 0
def evalWith (inp : Array Nat) (F : Nat) (gs : List Gate) : Array Nat :=
  gs.foldl (fun T (a, b, tt) =>
    let x := T[a]!; let y := T[b]!; let nx := F ^^^ x; let ny := F ^^^ y
    T.push ((if (tt >>> 1) % 2 = 1 then nx &&& y else 0) ||| (if (tt >>> 2) % 2 = 1 then x &&& ny else 0) |||
      (if (tt >>> 3) % 2 = 1 then x &&& y else 0) ||| (if tt % 2 = 1 then nx &&& ny else 0))) inp
def keyVal (w k r : Nat) : Nat := (List.range w).foldl (fun v l => v * 2 + (r >>> (2 * l + k)) % 2) 0
def outTab (w k l : Nat) : Nat :=
  let n := 2 * w
  (List.range (2 ^ n)).foldl (fun t r =>
      let a := keyVal w 0 r; let b := keyVal w 1 r
      let v := if k = 0 then min a b else max a b
      if (v >>> (w - 1 - l)) % 2 = 1 then t ||| (1 <<< r) else t) 0
def tie (inp : Array Nat) (F : Nat) (l : Nat) (c : Bool) : Nat :=
  let pick := fun x => if c then x else F ^^^ x
  pick inp[2*l]! &&& pick inp[2*l+1]!
def nk (F M x : Nat) : Nat := min (x &&& M) ((F ^^^ x) &&& M)
def depV (inp : Array Nat) (F x v : Nat) : Bool :=
  let V := inp[v]!
  (x &&& (F ^^^ V)) != ((x &&& V) >>> (2 ^ v))

structure St where
  circuits : Nat := 0
  hidden : Nat := 0
  lvl1four : List String := []
  names : List String := []
  h : Std.HashMap String Nat := {}
def St.bump (s : St) (k : String) : St := { s with h := s.h.insert k (s.h.getD k 0 + 1) }

def analyse (verbose : Bool) (name : String) (w : Nat) (gs : List Gate) (s : St) : IO St := do
  let n := 2 * w; let F := full n
  let inp := (List.range n).toArray.map (inputTable n)
  let T := evalWith inp F gs
  let outsOK := (List.range (min w 2)).all fun l => [0, 1].all fun k =>
    (T.toList.drop n).any fun t => nk F F t == nk F F (outTab w k l)
  if !outsOK then return s
  let lits := (T.toList.take n).map (nk F F)
  -- classes: (table, a, b, tt)
  let mut C : Array (Nat × Nat × Nat × Nat) := #[]
  let mut keys : Array Nat := #[]
  for (g, k) in gs.zipIdx do
    let x := T[n + k]!; let v := nk F F x
    if v != 0 && !lits.contains v && !keys.contains v then
      C := C.push (x, g.1, g.2.1, g.2.2); keys := keys.push v
  let lostOn := fun (M : Nat) =>
    let litR := (T.toList.take n).map (nk F M)
    let triv := fun x => nk F M x == 0 || litR.contains (nk F M x)
    (List.range C.size).map fun i =>
      let x := C[i]!.1
      triv x || (List.range i).any (fun l => !triv C[l]!.1 && nk F M C[l]!.1 == nk F M x)
  let cnt := fun (l : List Bool) => (l.filter id).length
  let mut s := { s with circuits := s.circuits + 1 }
  for c1 in [false, true] do
    let M1 := tie inp F 1 c1
    let L1 := lostOn M1
    if cnt L1 == 4 then s := { s with lvl1four := s!"{name} c1={c1} gates={gs.length}" :: s.lvl1four }
    if cnt L1 != 5 then continue
    s := { s with hidden := s.hidden + 1, names := s!"{name} w={w} c1={c1} gates={gs.length} classes={C.size}" :: s.names }
    let isL1 := fun (p : Nat) => p == 2 || p == 3
    let mut desc : List String := []
    -- readers
    let mut nXorLive := 0
    for i in [0:C.size] do
      let (x, a, b, tt) := C[i]!
      if !(isL1 a || isL1 b) then continue
      let both := isL1 a && isL1 b
      let m := if isL1 a then b else a
      let xorT := tt == 6 || tt == 9
      let dead := nk F M1 x == 0
      let mk := nk F F T[m]!
      let mcls := (List.range C.size).find? fun l => nk F F C[l]!.1 == mk
      let mdesc := match mcls with
        | none => if m < n then s!"lit{m}" else "trivgate"
        | some l => s!"c{l}{if L1[l]! then "(lost1)" else ""}"
      let kind := s!"{if both then "BOTH" else if xorT then "XOR" else "AND"}-{if dead then "dead" else "live"}"
      s := s.bump s!"reader {kind} mask {match mcls with | none => (if m < n then "literal" else "trivgate") | some l => if L1[l]! then "gate lost1" else "gate new"}"
      desc := s!"c{i}=({a},{b},{tt}) {kind} mask {mdesc}" :: desc
      match mcls with
      | none => pure ()
      | some l =>
        if !L1[l]! then
          if xorT && !dead then nXorLive := nXorLive + 1
          let dep := depV inp F T[m]! 0 || depV inp F T[m]! 1
          s := s.bump s!"newmask({kind}) dep0={dep}"
          for c0 in [false, true] do
            let MB := tie inp F 0 c0 &&& M1
            let LB := lostOn MB
            let deadB := nk F MB T[m]! == 0
            s := s.bump s!"newmask({kind}) lostB={LB[l]!} deadB={deadB}"
    s := s.bump s!"#XOR-live readers with new mask = {nXorLive}"
    for c0 in [false, true] do
      let MB := tie inp F 0 c0 &&& M1
      let LB := lostOn MB
      let extra := (List.range C.size).filter fun i => LB[i]! && !L1[i]!
      s := s.bump s!"w={w} extra={min extra.length 12}"
      let cstW := fun (p : Nat) => nk F MB T[p]! == 0
      let Z := extra.filter fun i => nk F MB C[i]!.1 == 0 || cstW C[i]!.2.1 || cstW C[i]!.2.2.1
      s := s.bump s!"local extras (dead or const input) ={min Z.length 12}"
      let rd0 := extra.filter fun i => C[i]!.2.1 < 2 || C[i]!.2.2.1 < 2
      s := s.bump s!"extras reading a_0/b_0 directly ={rd0.length}"
      let o0 := [outTab w 0 0, outTab w 1 0]
      for i in [0:C.size] do
        let (_, a, b, _) := C[i]!
        if (isL1 a || isL1 b) && nk F M1 C[i]!.1 != 0 then
          let m := if isL1 a then b else a
          s := s.bump s!"live reader mask: {if m < n then s!"literal level {m / 2}" else if o0.any (fun o => nk F M1 o == nk F M1 T[m]!) then "level-0 output on e1" else if nk F MB T[m]! == 0 then "blk-dead" else "blk-nonconst"}"
      let deadX := extra.filter fun i => nk F MB C[i]!.1 == 0
      s := s.bump s!"extra dead classes ={min deadX.length 9}"
      if verbose then
        IO.println s!"   c0={c0}: extra classes {extra.map fun i => (i, C[i]!.2, nk F MB C[i]!.1 == 0)}"
    if verbose then
      IO.println s!"HIDDEN {name} w={w} c1={c1} classes={C.size} lost1={(List.range C.size).filter fun i => L1[i]!}"
      IO.println s!"   classes={(List.range C.size).map fun i => (i, C[i]!.2)}"
      for d in desc.reverse do IO.println s!"   {d}"
  return s

def main (args : List String) : IO Unit := do
  let mut s : St := {}
  let verbose := args.head? == some "-v"
  for path in args do
    if path == "-v" then continue
    match Json.parse (← IO.FS.readFile path) with
    | .error _ => pure ()
    | .ok j =>
      match j.getObjValAs? Nat "w", j.getObjValAs? (Array (Array (Array Nat))) "circuits" with
      | .ok w, .ok cs =>
        if w < 3 then continue
        let mut i := 0
        for c in cs do
          s ← analyse verbose s!"{path}#{i}" w (c.toList.map fun g => (g[0]!, g[1]!, g[2]!)) s
          i := i + 1
      | _, _ => pure ()
  for nm in s.names.reverse do IO.println s!"HID {nm}"
  IO.println s!"circuits {s.circuits} hidden (circuit,c1) {s.hidden}; level-1 loss 4: {s.lvl1four.length} {s.lvl1four.take 5}"
  for (k, v) in s.h.toList.mergeSort (fun a b => a.1 ≤ b.1) do IO.println s!"{v}\t{k}"
