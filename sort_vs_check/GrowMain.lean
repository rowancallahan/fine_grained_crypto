module

public import SortVsCheck.CircTest
public import Lean.Data.Json

/-! `lake exe grow N W RMAX STARTS SEED FILE...`: share-splitting growth and lost-class classification.

Move (function preserving, Astra-style share split): gate `R = op(x, b)`, earlier wire `y`, `t = x ⊕ y`:
* `op` with an `x·b` term: `R = op(t, b) ⊕ (y·(c₁ ⊕ b))` (+3 gates);
* `op` affine in `x`: `R = op(t, b) ⊕ y` (+2 gates).
Greedy on (max tie loss, sum of tie losses), random choice among the best 3 moves.
For every circuit (input and grown) prints `r`, the six losses (j, c = 0/1) and, at each tie,
the kinds of the lost classes: out / rd (reads a_j or b_j) / X (= level-j output ⊕ literal) /
cs (a parent constant on the tie) / eq (parents equal up to complement on the tie) / nl (non-local). -/

open Lean SortVsCheck.CircTest

abbrev Circ := List (Nat × Nat × Nat)

def bitOf (tt a b : Nat) : Nat := (tt >>> (2 * a + b)) % 2

/-- swap the two inputs of a truth table -/
def swapTT (tt : Nat) : Nat :=
  bitOf tt 0 0 + 2 * bitOf tt 1 0 + 4 * bitOf tt 0 1 + 8 * bitOf tt 1 1

/-- Replace gate `i` (split on its first input) using `y`; `none` if not applicable. -/
def splitFirst (n : Nat) (gs : Circ) (i y : Nat) : Option Circ :=
  let (x, b, tt) := gs[i]!
  let c := bitOf tt 0 0
  let c1 := bitOf tt 1 0 ^^^ c
  let c3 := bitOf tt 1 1 ^^^ bitOf tt 1 0 ^^^ bitOf tt 0 1 ^^^ c
  if y == x || y == b || y ≥ n + i || c1 + c3 == 0 then none else
  let v := n + i
  let k := if c3 == 1 then 3 else 2
  let sh := fun u => if u ≥ v then u + k else u
  let blk : Circ := if c3 == 1 then
      [(x, y, 6), (v, b, tt), (y, b, if c1 == 1 then 4 else 8), (v + 1, v + 2, 6)]
    else [(x, y, 6), (v, b, tt), (v + 1, y, 6)]
  some (gs.take i ++ blk ++ (gs.drop (i + 1)).map fun (a, b', t) => (sh a, sh b', t))

def split (n : Nat) (gs : Circ) (i y : Nat) (side : Nat) : Option Circ :=
  if side == 0 then splitFirst n gs i y else
  let (x, b, tt) := gs[i]!
  splitFirst n (gs.set i (b, x, swapTT tt)) i y

def key (F M x : Nat) : Nat := min (x &&& M) ((F ^^^ x) &&& M)

/-- lost gates `(node, kind)` at tie (j, c) -/
def lostList (n w : Nat) (T : Array Nat) (gs : Circ) (j : Nat) (c : Bool) : List (Nat × Nat) := Id.run do
  let F := full n
  let M := tieMask n j c
  let inK := (List.range n).map fun v => key F F T[v]!
  let inR := (List.range n).map fun v => key F M T[v]!
  let outs := [sortOut n w 0 j, sortOut n w 1 j]
  let mut seenF : List Nat := []
  let mut seenR : List Nat := []
  let mut cnt : List (Nat × Nat) := []
  for h : i in [0:gs.length] do
    let (a, b, _) := gs[i]!
    let t := T[n + i]!
    let kf := key F F t
    if kf == 0 || inK.contains kf || seenF.contains kf then continue
    seenF := kf :: seenF
    let kr := key F M t
    if !(kr == 0 || inR.contains kr || seenR.contains kr) then
      seenR := kr :: seenR; continue
    let kind :=
      if outs.any (fun o => key F F o == kf) then 0
      else if [a, b].any (fun u => u == 2 * j || u == 2 * j + 1) then 1
      else if outs.any (fun o => (List.range n).any fun v => key F F (o ^^^ T[v]!) == 0 ||
          key F F (o ^^^ t ^^^ T[v]!) == 0) then 2
      else if key F M T[a]! == 0 || key F M T[b]! == 0 then 3
      else if key F M (T[a]! ^^^ T[b]!) == 0 then 4
      else 5
    cnt := cnt ++ [(n + i, kind)]
  return cnt

/-- lost-class kinds at tie (j, c): [out, rd, X, cs, eq, nl] -/
def lostKinds (n w : Nat) (T : Array Nat) (gs : Circ) (j : Nat) (c : Bool) : List Nat :=
  let l := lostList n w T gs j c
  (List.range 6).map fun k => (l.filter (·.2 == k)).length

def losses (n w : Nat) (gs : Circ) : List Nat :=
  (List.range w).flatMap fun j => [false, true].map fun c => exactLoss n gs j c

def score (n w : Nat) (gs : Circ) : Nat × Nat :=
  let l := losses n w gs
  (l.foldl max 0, l.sum)

def report (n w : Nat) (tag : String) (gs : Circ) : IO Unit := do
  let T := evalC n gs
  let l := losses n w gs
  let kinds := (List.range w).flatMap fun j => [false, true].map fun c => lostKinds n w T gs j c
  IO.println s!"{tag} r={gs.length} max={l.foldl max 0} loss={l} kinds={kinds}"
  if tag == "held" && (← IO.getEnv "DIAG").isSome then
    for j in [0:w] do
      for c in [false, true] do IO.println s!"  tie ({j},{c}) lost (node,kind) {lostList n w T gs j c}"


/-- Remove gates nobody reads, except the first gate realising each sorter output (up to complement). -/
partial def prune (n w : Nat) (gs : Circ) : Circ :=
  let T := evalC n gs
  let F := full n
  let outs := (List.range w).flatMap fun l => [0, 1].map fun k => key F F (sortOut n w k l)
  let keep := outs.filterMap fun o => (List.range gs.length).find? fun i => key F F T[n + i]! == o
  let dead := (List.range gs.length).reverse.find? fun i =>
    !keep.contains i && !gs.any (fun g => g.1 == n + i || g.2.1 == n + i)
  let dup := (List.range gs.length).find? fun i => !keep.contains i &&
    (List.range (n + i)).any fun u => T[u]! == T[n + i]! || T[u]! == F ^^^ T[n + i]!
  match dead with
  | none =>
    match dup with
    | none => gs
    | some i =>
      let u := ((List.range (n + i)).find? fun u => T[u]! == T[n + i]! || T[u]! == F ^^^ T[n + i]!).get!
      let neg := T[u]! != T[n + i]!
      let v := n + i
      let negA := fun tt => bitOf tt 1 0 + 2 * bitOf tt 1 1 + 4 * bitOf tt 0 0 + 8 * bitOf tt 0 1
      let negB := fun tt => bitOf tt 0 1 + 2 * bitOf tt 0 0 + 4 * bitOf tt 1 1 + 8 * bitOf tt 1 0
      let gs' := gs.map fun (a, b, tt) =>
        let tt1 := if a == v && neg then negA tt else tt
        let tt2 := if b == v && neg then negB tt1 else tt1
        (if a == v then u else a, if b == v then u else b, tt2)
      if gs'.any (fun g => g.1 == g.2.1) then gs else prune n w gs'
  | some i =>
    let sh := fun u => if u > n + i then u - 1 else u
    prune n w (gs.take i ++ (gs.drop (i + 1)).map fun (a, b, t) => (sh a, sh b, t))

/-- All ways to re-derive gate `i` from two earlier nodes (function preserving), then prune. -/
def reroutes (n w : Nat) (gs : Circ) : Array Circ := Id.run do
  let T := evalC n gs
  let F := full n
  let mut out := #[]
  for i in [0:gs.length] do
    let t := T[n + i]!
    for u in [0:n + i] do
      for v in [u + 1:n + i] do
        for tt in [1:15] do
          if tt == 3 || tt == 5 || tt == 10 || tt == 12 then continue
          if gateTable n tt T[u]! T[v]! == t && (u, v, tt) != gs[i]! then
            out := out.push (prune n w (gs.set i (u, v, tt)))
  return out

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

public def main (args : List String) : IO Unit := do
  let n := args[0]!.toNat!
  let w := args[1]!.toNat!
  let rmax := args[2]!.toNat!
  let starts := args[3]!.toNat!
  let mut seed := args[4]!.toNat!
  let mut circs : Array Circ := #[]
  for path in args.drop 6 do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    for c in cs do circs := circs.push (c.toList.map fun g => (g[0]!, g[1]!, g[2]!))
  let mut best : Array (Nat × Nat) := Array.replicate (rmax + 4) (1000, 0)
  for gs in circs do
    assert! isSorter n w gs
    report n w "held" gs
    let s := score n w gs
    if gs.length < best.size && s.1 < best[gs.length]!.1 then best := best.set! gs.length (s.1, 1)
    else if gs.length < best.size && s.1 == best[gs.length]!.1 then
      best := best.modify gs.length fun p => (p.1, p.2 + 1)
  -- simulated annealing; `starts` = number of runs, each `iters` proposals
  let iters := (args[5]!).toNat!
  for st in [0:starts] do
    if circs.size == 0 then break
    seed := lcg seed
    let mut gs := circs[seed % circs.size]!
    let mut cur := score n w gs
    for it in [0:iters] do
      let temp : Float := 3.0 * (1.0 - it.toFloat / iters.toFloat) + 0.05
      seed := lcg seed
      let i := (seed >>> 20) % gs.length
      seed := lcg seed
      let prop : Option Circ :=
        if (seed >>> 40) % 2 == 0 && gs.length + 3 ≤ rmax then
          split n gs i ((seed >>> 8) % (n + i)) ((seed >>> 50) % 2)
        else
          let T := evalC n gs
          let t := T[n + i]!
          let opts := (List.range (n + i)).flatMap fun u => (List.range (n + i)).flatMap fun v =>
            if u < v then ([1, 2, 4, 6, 7, 8, 9, 11, 13, 14].filter fun tt =>
              gateTable n tt T[u]! T[v]! == t && (u, v, tt) != gs[i]!).map fun tt => (u, v, tt) else []
          if opts.isEmpty then none else some (prune n w (gs.set i opts[(seed >>> 8) % opts.length]!))
      match prop with
      | none => pure ()
      | some g' =>
        let sc := score n w g'
        let d : Float := (10 * sc.1 + sc.2).toFloat - (10 * cur.1 + cur.2).toFloat
        seed := lcg seed
        let u : Float := ((seed >>> 11) % 1000000).toFloat / 1000000.0
        if d ≤ 0 || u < Float.exp (-d / temp) then
          gs := g'; cur := sc
          if gs.length < best.size then
            if sc.1 < best[gs.length]!.1 then
              best := best.set! gs.length (sc.1, 1)
              report n w s!"sa{st}" gs
              IO.println s!"circ {gs}"
            else if sc.1 == best[gs.length]!.1 then best := best.modify gs.length fun p => (p.1, p.2 + 1)
    report n w s!"saEnd{st}" gs
  for r in [0:best.size] do
    if best[r]!.1 < 1000 then IO.println s!"curve r={r} minMaxLoss={best[r]!.1} hits={best[r]!.2}"
