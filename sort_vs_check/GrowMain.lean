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

/-- lost gates `(node, kind)` under the restriction to rows `M`, tied levels `lv` -/
def lostListM (n w : Nat) (T : Array Nat) (gs : Circ) (lv : List Nat) (M : Nat) : List (Nat × Nat) := Id.run do
  let F := full n
  let inK := (List.range n).map fun v => key F F T[v]!
  let inR := (List.range n).map fun v => key F M T[v]!
  let outs := lv.flatMap fun j => [sortOut n w 0 j, sortOut n w 1 j]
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
      else if [a, b].any (fun u => lv.any fun j => u == 2 * j || u == 2 * j + 1) then
        (if outs.any (fun o => (List.range n).any fun v => key F F (o ^^^ t ^^^ T[v]!) == 0) then 6 else 1)
      else if outs.any (fun o => (List.range n).any fun v => key F F (o ^^^ t ^^^ T[v]!) == 0) then 2
      else if key F M T[a]! == 0 || key F M T[b]! == 0 then 3
      else if key F M (T[a]! ^^^ T[b]!) == 0 then 4
      else 5
    cnt := cnt ++ [(n + i, kind)]
  return cnt

/-- lost gates `(node, kind)` at tie (j, c) -/
def lostList (n w : Nat) (T : Array Nat) (gs : Circ) (j : Nat) (c : Bool) : List (Nat × Nat) :=
  lostListM n w T gs [j] (tieMask n j c)

/-- lost-class kinds at tie (j, c): [out, rd, X, cs, eq, nl, rd∧X] -/
def lostKinds (n w : Nat) (T : Array Nat) (gs : Circ) (j : Nat) (c : Bool) : List Nat :=
  let l := lostList n w T gs j c
  (List.range 7).map fun k => (l.filter (·.2 == k)).length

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


/-- Topologically relabel gate definitions `defs` (node `n + k` defined by `defs[k]`, references in any order). -/
def relabel (n : Nat) (defs : Array (Nat × Nat × Nat)) : Option Circ := Id.run do
  let m := defs.size
  let mut placed : Array (Option Nat) := Array.replicate m none   -- old gate k ↦ new position
  let mut order : Array Nat := #[]
  for _ in [0:m] do
    let ready := (List.range m).find? fun k => placed[k]!.isNone &&
      [defs[k]!.1, defs[k]!.2.1].all fun u => u < n || placed[u - n]!.isSome
    match ready with
    | none => return none
    | some k => placed := placed.set! k (some order.size); order := order.push k
  let ren := fun u => if u < n then u else n + (placed[u - n]!).get!
  return some (order.toList.map fun k => let (a, b, t) := defs[k]!; (ren a, ren b, t))

/-- descendants of node `v` (including `v`) -/
def descOf (n : Nat) (gs : Circ) (v : Nat) : Array Bool := Id.run do
  let mut d : Array Bool := Array.replicate (n + gs.length) false
  d := d.set! v true
  for h : i in [0:gs.length] do
    let (a, b, _) := gs[i]!
    if d[a]! || d[b]! then d := d.set! (n + i) true
  return d

def ops : List Nat := [1, 2, 4, 6, 7, 8, 9, 11, 13, 14]

/-- the half of `f` on rows `M` as one of 0, 1, x, ¬x: returns bits (x=0 value, x=1 value) -/
def halfAs (M f x : Nat) : Option (Nat × Nat) :=
  let fm := f &&& M; let xm := x &&& M
  if fm == 0 then some (0, 0) else if fm == M then some (1, 1)
  else if fm == xm then some (0, 1) else if fm == (M ^^^ xm) then some (1, 0) else none

/-- a gate `op2` with `gateTable op2 h x = f`, if any (non-degenerate) -/
def op2For (F h x f : Nat) : Option Nat :=
  match halfAs (F ^^^ h) f x, halfAs h f x with
  | some (a0, a1), some (b0, b1) =>
    let tt := a0 + 2 * a1 + 4 * b0 + 8 * b1
    if [0, 3, 5, 10, 12, 15].contains tt then none else some tt
  | _, _ => none

/-- evaluate with gate `i` complemented -/
def evalFlip (n : Nat) (gs : Circ) (i : Nat) : Array Nat :=
  let F := full n
  (gs.zipIdx).foldl (fun acc (g, k) =>
    let v := gateTable n g.2.2 acc[g.1]! acc[g.2.1]!
    acc.push (if k == i then F ^^^ v else v)) ((List.range n).toArray.map (inputTable n))

/-- rows where flipping gate `i` changes some sorter output (outputs = first realising gates) -/
def careOf (n w : Nat) (gs : Circ) (i : Nat) : Nat :=
  let T := evalC n gs
  let T' := evalFlip n gs i
  let F := full n
  let outs := (List.range w).flatMap fun l => [0, 1].map fun k => key F F (sortOut n w k l)
  let idx := outs.filterMap fun o => (List.range gs.length).find? fun j => key F F T[n + j]! == o
  idx.foldl (fun c j => c ||| (T[n + j]! ^^^ T'[n + j]!)) 0

/-- Column replacements of gate `i`: 1-gate `op(u,v)` or 2-gate `op2(op1(u,v), x)` over non-descendants. -/
def colReplace (n w : Nat) (gs : Circ) (i : Nat) (two : Bool) : Array Circ := Id.run do
  let T := evalC n gs
  let F := full n
  let v := n + i
  let f := T[v]!
  let care := careOf n w gs i
  let d := descOf n gs v
  let C := (List.range (n + gs.length)).filter fun u => !d[u]!
  let base := gs.toArray
  let mut out := #[]
  for u in C do
    for u' in C do
      if u' ≤ u then continue
      for op in ops do
        let h := gateTable n op T[u]! T[u']!
        if (h ^^^ f) &&& care == 0 then
          if (u, u', op) != gs[i]! then
            match relabel n (base.set! i (u, u', op)) with
            | some g => out := out.push (prune n w g)
            | none => pure ()
        else if two then
          for x in C do
            if x == u || x == u' then continue
            match halfAs (care &&& (F ^^^ h)) f T[x]!, halfAs (care &&& h) f T[x]! with
            | some (a0, a1), some (b0, b1) =>
              let op2 := a0 + 2 * a1 + 4 * b0 + 8 * b1
              if ![0, 3, 5, 10, 12, 15].contains op2 then
                let hid := n + base.size
                match relabel n ((base.set! i (hid, x, op2)).push (u, u', op)) with
                | some g => out := out.push (prune n w g)
                | none => pure ()
            | _, _ => pure ()
  return out

/-- shrink search: keep max tie loss ≤ K, allow r ≤ current + 1, minimise r -/
def shrink (n w K steps seed0 : Nat) (gs0 : Circ) (Ktop : Nat := K) : IO Unit := do
  let kl : List Nat := (((← IO.getEnv "KLEVELS").getD "").splitOn ",").filterMap (·.toNat?)
  let okL := fun (l : List Nat) => if kl.isEmpty then
      (l.drop 2).foldl max 0 ≤ K && (l.take 2).foldl max 0 ≤ Ktop
    else (List.range w).all fun j => max l[2 * j]! l[2 * j + 1]! ≤ kl.getD j 1000
  let mut gs := gs0
  let mut best := gs0
  let mut seed := seed0
  for st in [0:steps] do
    let r := gs.length
    let mut cands : Array Circ := #[]
    let mut nodes : List Nat := []
    for _ in [0:6] do
      seed := lcg seed
      nodes := ((seed >>> 33) % gs.length) :: nodes
    for i in nodes.eraseDups do
      for g in colReplace n w gs i true do
        if g.length ≤ r + 1 && isSorter n w g then
          let l := losses n w g
          if okL l then cands := cands.push g
    if cands.isEmpty then IO.println s!"step {st}: stuck at r={r}"; (← IO.getStdout).flush; break
    let rmin := cands.foldl (fun a g => min a g.length) 1000
    let pool := if rmin < r then cands.filter (·.length == rmin)
      else let eq := cands.filter (·.length ≤ r); if eq.isEmpty then cands else
        (if (lcg seed >>> 30) % 10 == 0 then cands else eq)
    seed := lcg seed
    gs := pool[(seed >>> 33) % pool.size]!
    if gs.length < best.length then
      best := gs
      IO.println s!"step {st}: new best r={gs.length} loss={losses n w gs}"
      IO.println s!"circ {gs}"; (← IO.getStdout).flush
  IO.println s!"final best r={best.length} K={K} loss={losses n w best}"
  IO.println s!"circ {best}"

/-- block ties: for each block start `j` (levels j..j+a-1) and values, (j, values, loss) -/
def blockLosses (n w a : Nat) (gs : Circ) : List (Nat × Nat × Nat) :=
  let full' := classesOn n gs (full n)
  (List.range (w - a + 1)).flatMap fun j => (List.range (2 ^ a)).map fun code =>
    let M := (List.range a).foldl (fun M l => M &&& tieMask n (j + l) ((code >>> l) % 2 == 1)) (full n)
    (j, code, full' - classesOn n gs M)

def blockMask (n a j code : Nat) : Nat :=
  (List.range a).foldl (fun M l => M &&& tieMask n (j + l) ((code >>> l) % 2 == 1)) (full n)

/-- MidSeqMax / TopFiveAny data: (top losses, level-1 losses, K = min level-1 loss,
max over c0 of block loss with c1 = a minimising value (max over minimisers)) -/
def midData (n w : Nat) (gs : Circ) : (Nat × Nat) × (Nat × Nat) × Nat × Nat :=
  let t0 := exactLoss n gs 0 false; let t1 := exactLoss n gs 0 true
  let l0 := exactLoss n gs 1 false; let l1 := exactLoss n gs 1 true
  let K := min l0 l1
  let full' := classesOn n gs (full n)
  let blk := fun (c0 c1 : Bool) => full' - classesOn n gs (tieMask n 0 c0 &&& tieMask n 1 c1)
  let cs := (if l0 == K then [false] else []) ++ (if l1 == K then [true] else [])
  let B := cs.foldl (fun m c1 => max m (max (blk false c1) (blk true c1))) 0
  ((t0, t1), (l0, l1), K, B)

/-- annealing with care-set replacements; cost = 10·max + sum + lam·r; prints best max loss per r -/
def anneal (n w rmax iters seed0 lam : Nat) (gs0 : Circ) : IO Unit := do
  let mut gs := gs0
  let mut seed := seed0
  let blk := ((← IO.getEnv "BLOCK").getD "0").toNat!
  let deep := ((← IO.getEnv "DEEP").getD "0").toNat!
  -- level-2 mask penalty: non-output readers of level 2 that are not XOR-masked, plus equal masks
  let maskPen := fun (g : Circ) => Id.run do
    let T := evalC n g
    let F := full n
    let outs := [sortOut n w 0 2, sortOut n w 1 2].map (key F F)
    let mut bad := 0
    let mut cos : List Nat := []
    for h : i in [0:g.length] do
      let (a, b, tt) := g[i]!
      let ia := a == 4 || a == 5
      let ib := b == 4 || b == 5
      if (ia || ib) && !outs.contains (key F F T[n + i]!) then
        if (ia && ib) || !(tt == 6 || tt == 9) then bad := bad + 1
        else cos := (key F F T[if ia then b else a]!) :: cos
    if cos.length != cos.eraseDups.length then bad := bad + 1
    return bad
  let maskAll := ((← IO.getEnv "MASKALL").getD "0").toNat!
  -- penalty over all levels ≥ 1 (and top non-output readers): readers not XOR-masked, equal masks
  let maskPenAll := fun (g : Circ) => Id.run do
    let T := evalC n g
    let F := full n
    let mut bad := 0
    for l in [0:w] do
      let outs := [sortOut n w 0 l, sortOut n w 1 l].map (key F F)
      let mut cos : List Nat := []
      for h : i in [0:g.length] do
        let (a, b, tt) := g[i]!
        let ia := a == 2 * l || a == 2 * l + 1
        let ib := b == 2 * l || b == 2 * l + 1
        if (ia || ib) && !outs.contains (key F F T[n + i]!) then
          if (ia && ib) || !(tt == 6 || tt == 9) then bad := bad + 1
          else cos := (key F F T[if ia then b else a]!) :: cos
      if cos.length != cos.eraseDups.length then bad := bad + 1
    return bad
  let obj := (← IO.getEnv "OBJ").getD ""
  let objCost := fun (g : Circ) =>
    let ((t0, t1), _, K, B) := midData n w g
    let kt := (obj.drop 3).toNat!
    if obj == "top" then 10 * max t0 t1 + t0 + t1
    else 20 * (if K ≥ kt then K - kt else kt - K) + B
  let objVal := fun (g : Circ) =>
    let ((t0, t1), _, K, B) := midData n w g
    if obj == "top" then max t0 t1 else (if K == (obj.drop 3).toNat! then B else 1000)
  let mval := fun (g : Circ) => if obj != "" then objVal g else if deep > 0 then ((losses n w g).drop 4).foldl max 0
    else if blk == 0 then ((losses n w g).drop 2).foldl max 0
    else (blockLosses n w blk g).foldl (fun m x => max m x.2.2) 0
  let cost := fun (g : Circ) =>
    if obj != "" then objCost g + lam * g.length else
    if deep > 0 then let d := (losses n w g).drop 4
      10 * d.foldl max 0 + d.sum + lam * g.length + (if deep == 2 then 30 * maskPen g else 0)
    else if blk == 0 then let l := losses n w g; let nt := l.drop 2
      10 * nt.foldl max 0 + nt.sum + (l.take 2).foldl max 0 + lam * g.length
    else let bl := (blockLosses n w blk g).map (·.2.2)
      10 * bl.foldl max 0 + bl.sum + lam * g.length + (if maskAll == 1 then 30 * maskPenAll g else 0)
  let mut cur := cost gs
  let mut best : Array Nat := Array.replicate (rmax + 3) 1000
  for it in [0:iters] do
    let temp : Float := 4.0 * (1.0 - it.toFloat / iters.toFloat) + 0.1
    seed := lcg seed
    let i := (seed >>> 20) % gs.length
    seed := lcg seed
    let cands := colReplace n w gs i ((seed >>> 40) % 2 == 0)
    if cands.isEmpty then continue
    seed := lcg seed
    let g' := cands[(seed >>> 33) % cands.size]!
    if g'.length > rmax || !isSorter n w g' then continue
    let c' := cost g'
    seed := lcg seed
    let u : Float := ((seed >>> 11) % 1000000).toFloat / 1000000.0
    if c' ≤ cur || u < Float.exp ((cur.toFloat - c'.toFloat) / temp) then
      gs := g'; cur := c'
      let m := mval gs
      if m < best[gs.length]! && (deep != 2 || maskPen gs == 0) then
        best := best.set! gs.length m
        IO.println s!"it {it}: r={gs.length} max={m} loss={losses n w gs}"
        IO.println s!"circ {gs}"; (← IO.getStdout).flush
  for r in [0:best.size] do
    if best[r]! < 1000 then IO.println s!"curve r={r} minMaxLoss={best[r]!}"


/-- deep-tie reader report: readers of level j with shape (1 both, 2 AND-type, 3 XOR-masked) and
restriction (`c0`/`c1` constant, `+v`/`-v` equal to node v up to sign, `new`), lost list, extra-loss tags -/
def deepTie (n w : Nat) (T : Array Nat) (gs : Circ) (j : Nat) (c : Bool) :
    List (Nat × Nat × String) × List (Nat × Nat) × List (Nat × String) × Bool := Id.run do
  let F := full n
  let M := tieMask n j c
  let isIn := fun u => u == 2 * j || u == 2 * j + 1
  let restr := fun (x : Nat) =>
    if x &&& M == 0 then "c0" else if x &&& M == M then "c1" else
    match (List.range (n + gs.length)).find? (fun v => key F M T[v]! == key F M x && T[v]! != x) with
    | some v => s!"±{v}" | none => "new"
  let mut rds : List (Nat × Nat × String) := []
  for h : i in [0:gs.length] do
    let (a, b, tt) := gs[i]!
    if isIn a || isIn b then
      let isOut := [sortOut n w 0 j, sortOut n w 1 j].any fun o => key F F o == key F F T[n + i]!
      let shape := if isOut then 0 else if isIn a && isIn b then 1 else if tt == 6 || tt == 9 then 3 else 2
      rds := rds ++ [(n + i, shape, restr T[n + i]!)]
  let lost := lostList n w T gs j c
  let constRd := (rds.filter fun r => r.2.1 != 0 && (r.2.2 == "c0" || r.2.2 == "c1")).map (·.1)
  let nonOut := rds.filter (·.2.1 != 0)
  let extra := (lost.filter fun p => p.2 == 3 || p.2 == 4 || p.2 == 5).map fun (v, _) =>
    let (a, b, _) := gs[v - n]!
    (v, if constRd.contains a || constRd.contains b then "C-const"
        else if nonOut.all (·.2.1 == 3) then "C-masked" else "other")
  return (rds, lost, extra, nonOut.all (·.2.1 == 3))

/-- isolation at tie (j, c): dead gates (constant on the tie cube) and those with a directed path
to an output gate of another level -/
def isoTie (n w : Nat) (T : Array Nat) (gs : Circ) (j : Nat) (c : Bool) : List Nat × List Nat := Id.run do
  let F := full n
  let M := tieMask n j c
  let dead := (List.range gs.length).filter fun i => let x := T[n + i]! &&& M; x == 0 || x == M
  let outOther := (List.range w).filter (· != j) |>.flatMap fun l => [0, 1].filterMap fun k =>
    (List.range gs.length).find? fun i => key F F T[n + i]! == key F F (sortOut n w k l)
  -- reach[i] = gate i reaches some other-level output
  let mut reach : Array Bool := Array.replicate gs.length false
  for i' in [0:gs.length] do
    let i := gs.length - 1 - i'
    if outOther.contains i then reach := reach.set! i true
    else
      let rd := (List.range gs.length).any fun k => k > i && reach[k]! &&
        (gs[k]!.1 == n + i || gs[k]!.2.1 == n + i)
      if rd then reach := reach.set! i true
  return (dead.map (n + ·), (dead.filter fun i => reach[i]!).map (n + ·))

/-- LostSets checks for one circuit: per value choice `c` (c₀ = false) returns
(c, losses per level, FiveAt, Disj (i) violations, (ii) violations, |top ∩ L₁|, never-lost count, overlap detail) -/
def lostReport (n w : Nat) (gs : Circ) : IO (List Bool) := do
  let T := evalC n gs
  let m := w
  let mut flags : List Bool := []
  for code in [0:2 ^ (m - 1)] do
    let c : List Bool := false :: (List.range (m - 1)).map fun j => (code >>> j) % 2 == 1
    let L := (List.range m).map fun j => (lostList n w T gs j c[j]!)
    let S := L.map fun l => l.map (·.1)
    let five := (List.range m).all fun j => j == 0 || S[j]!.length ≥ 5
    let mut d1 : List String := []
    for j in [1:m] do
      for j' in [j + 1:m] do
        let o := S[j]!.filter (S[j']!.contains ·)
        if !o.isEmpty then
          d1 := d1 ++ [s!"L{j}∩L{j'}={o.map fun g => (g, (L[j]!.lookup g).get!, (L[j']!.lookup g).get!)}"]
    let mut d2 : List String := []
    for j in [2:m] do
      let o := S[0]!.filter (S[j]!.contains ·)
      if !o.isEmpty then
        d2 := d2 ++ [s!"L0∩L{j}={o.map fun g => (g, (L[0]!.lookup g).get!, (L[j]!.lookup g).get!)}"]
    let o01 := S[0]!.filter (S[1]!.contains ·)
    let never := (List.range gs.length).filter fun i => !S.any (·.contains (n + i))
    let ok := d1.isEmpty && d2.isEmpty && o01.length ≤ 1
    let survOk := never.length ≥ m - 2
    flags := flags ++ [five && !ok, five && !survOk]
    IO.println s!"  c={c.map fun b => if b then 1 else 0} loss={S.map (·.length)} five={five} disj={ok} L0∩L1={o01.map fun g => (g, (L[0]!.lookup g).get!, (L[1]!.lookup g).get!)} {d1} {d2} never={never.length} (m-2={m - 2})"
  return flags

/-- steepest descent on (max non-top loss, sum non-top, r) over all care-set replacements, r ≤ rmax -/
def repair (n w rmax steps seed0 : Nat) (gs0 : Circ) : IO Unit := do
  let mut gs := gs0
  let mut seed := seed0
  let sc := fun (g : Circ) => let l := (losses n w g).drop 2; (l.foldl max 0, l.sum, g.length)
  let lt := fun (a b : Nat × Nat × Nat) => a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 ||
    (a.2.1 == b.2.1 && a.2.2 < b.2.2)))
  let mut seen : List Circ := [gs]
  for st in [0:steps] do
    let cur := sc gs
    let mut bestS := (1000, 0, 0)
    let mut pool : Array Circ := #[]
    for i in [0:gs.length] do
      for g in colReplace n w gs i true do
        if g.length ≤ rmax && !seen.contains g && isSorter n w g then
          let s' := sc g
          if lt s' bestS then bestS := s'; pool := #[g]
          else if s' == bestS then pool := pool.push g
    if pool.isEmpty then IO.println s!"step {st}: no move"; break
    seed := lcg seed
    gs := pool[(seed >>> 33) % pool.size]!
    seen := gs :: seen
    IO.println s!"step {st}: r={gs.length} loss={losses n w gs} (from {cur})"
    if lt (sc gs) cur then IO.println s!"circ {gs}"
    (← IO.getStdout).flush

public def main (args : List String) : IO Unit := do
  if args[0]! == "mid" then
    -- mid N W FILE...: top losses, level-1 losses, K, max_c0 block loss at the better c1
    let n := args[1]!.toNat!; let w := args[2]!.toNat!
    for path in args.drop 3 do
      let js ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
      let cs ← IO.ofExcept (js.getObjValAs? (Array (Array (Array Nat))) "circuits")
      for c in cs do
        let gs : Circ := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
        if w == 2 then
          IO.println s!"mid {path} r={gs.length} top=({exactLoss n gs 0 false},{exactLoss n gs 0 true})"
        else
          let ((t0, t1), (l0, l1), K, B) := midData n w gs
          IO.println s!"mid {path} r={gs.length} top=({t0},{t1}) lvl1=({l0},{l1}) K={K} blockMax={B} residualTop={B - K}"
    return
  if args[0]! == "iso" then
    -- iso N W FILE...: isolation per level/value, with loss
    let n := args[1]!.toNat!; let w := args[2]!.toNat!
    for path in args.drop 3 do
      let js ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
      let cs ← IO.ofExcept (js.getObjValAs? (Array (Array (Array Nat))) "circuits")
      for c in cs do
        let gs : Circ := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
        let T := evalC n gs
        IO.println s!"circuit {path} r={gs.length}"
        for j in [0:w] do
          for cv in [false, true] do
            let (dead, leak) := isoTie n w T gs j cv
            IO.println s!"  tie ({j},{if cv then 1 else 0}) loss={exactLoss n gs j cv} isolated={leak.isEmpty} dead={dead} leaking={leak}"
    return
  if args[0]! == "deep" then
    -- deep N W FILE...: reader shapes at deep ties (levels ≥ 2)
    let n := args[1]!.toNat!; let w := args[2]!.toNat!
    for path in args.drop 3 do
      let js ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
      let cs ← IO.ofExcept (js.getObjValAs? (Array (Array (Array Nat))) "circuits")
      for c in cs do
        let gs : Circ := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
        let T := evalC n gs
        IO.println s!"circuit {path} r={gs.length}"
        for j in [2:w] do
          for cv in [false, true] do
            let (rds, lost, extra, allR3) := deepTie n w T gs j cv
            IO.println s!"  tie ({j},{if cv then 1 else 0}) loss={lost.length} allR3={allR3} readers={rds} extra={extra}"
    return
  if args[0]! == "block" then
    -- block N W A FILE...: block-tie losses; kinds 0 out 1 rd 2 X 3 cs 4 eq 5 nl 6 rd∧X
    let n := args[1]!.toNat!; let w := args[2]!.toNat!; let a := args[3]!.toNat!
    for path in args.drop 4 do
      let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
      let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
      for c in cs do
        let gs : Circ := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
        let bl := blockLosses n w a gs
        let T := evalC n gs
        let mx := bl.foldl (fun m x => max m x.2.2) 0
        let topMx := (bl.filter (·.1 == 0)).foldl (fun m x => max m x.2.2) 0
        let ntMx := (bl.filter (·.1 != 0)).foldl (fun m x => max m x.2.2) 0
        let kinds := bl.map fun (j0, code, _) =>
          let l := lostListM n w T gs ((List.range a).map (j0 + ·)) (blockMask n a j0 code)
          (List.range 7).map fun k => (l.filter (fun (p : Nat × Nat) => p.2 == k)).length
        IO.println s!"block a={a} {path} r={gs.length} max={mx} top={topMx} nontop={ntMx} target={6 * a} losses={bl.map (·.2.2)} kinds={kinds}"
    return
  if args[0]! == "repair" then
    -- repair N W RMAX STEPS SEED FILE IDX
    let n := args[1]!.toNat!; let w := args[2]!.toNat!
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile args[6]!))
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    let gs : Circ := (cs[args[7]!.toNat!]!).toList.map fun g => (g[0]!, g[1]!, g[2]!)
    repair n w args[3]!.toNat! args[4]!.toNat! args[5]!.toNat! gs
    return
  if args[0]! == "lost" then
    -- lost N W FILE...: LostSets checks (kinds: 0 out 1 rd 2 X 3 cs 4 eq 5 nl)
    let n := args[1]!.toNat!; let w := args[2]!.toNat!
    for path in args.drop 3 do
      let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
      let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
      for c in cs do
        let gs : Circ := c.toList.map fun g => (g[0]!, g[1]!, g[2]!)
        let F := full n
        let T := evalC n gs
        let N := ((T.toList.drop n).map (key F F)).eraseDups.filter (fun k =>
          k != 0 && !((List.range n).any fun v => key F F T[v]! == k)) |>.length
        IO.println s!"circuit {path} r={gs.length} N={N} 6m-5={6 * w - 5}"
        let fl ← lostReport n w gs
        IO.println s!"  summary disjFail={fl.zipIdx.any fun (b, i) => i % 2 == 0 && b} survFail={fl.zipIdx.any fun (b, i) => i % 2 == 1 && b}"
    return
  if args[0]! == "anneal" then
    -- anneal N W RMAX ITERS SEED LAM FILE IDX
    let n := args[1]!.toNat!; let w := args[2]!.toNat!
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile args[7]!))
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    let gs : Circ := (cs[args[8]!.toNat!]!).toList.map fun g => (g[0]!, g[1]!, g[2]!)
    anneal n w args[3]!.toNat! args[4]!.toNat! args[5]!.toNat! args[6]!.toNat! gs
    return
  if args[0]! == "shrink" then
    -- shrink N W K STEPS SEED FILE IDX
    let n := args[1]!.toNat!; let w := args[2]!.toNat!
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile args[6]!))
    let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
    let gs : Circ := (cs[args[7]!.toNat!]!).toList.map fun g => (g[0]!, g[1]!, g[2]!)
    shrink n w args[3]!.toNat! args[4]!.toNat! args[5]!.toNat! gs (if args.length > 8 then args[8]!.toNat! else args[3]!.toNat!)
    return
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
