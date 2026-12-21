module

public import SortVsCheck.Adversary
public import SortVsCheck.LongCircs
public import Lean.Data.Json

/-! `lake exe adversary FILE…` (widths ≤ 5): top-block typed / frontier counts (`SortVsCheck.Adv.stats`)
for every circuit of the JSON pools plus `stdCirc`/`chainCirc` 3…5. One line per circuit when `DIAG=1`;
always the histograms. `lake exe adversary mut ITERS SEED FILE IDX`: random share-split walk. -/

open Lean SortVsCheck.CircTest SortVsCheck.Adv

def bump (l : List (String × Nat)) (s : String) : List (String × Nat) :=
  if l.any (·.1 == s) then l.map fun (t, k) => if t == s then (t, k + 1) else (t, k) else l ++ [(s, 1)]

/-- per circuit: `[loss, typed, front, typedMin, frontMin, sumMin]` at the tie with the largest loss, then
max over ties of `typed`, `front`, `typed+front`, joint (some tie has typed ≥ 10 ∧ front ≥ 2), and the
same four for the rewired minima. -/
def summary (S : List Stat) : List Nat :=
  let mx := fun (f : Stat → Nat) => S.foldl (fun m s => max m (f s)) 0
  let b := S.foldl (fun b s => if s.loss > b.loss then s else b) S.head!
  [b.loss, b.typed, b.front, b.typedMin, b.frontMin, b.sumMin,
   mx (·.typed), mx (·.front), mx (fun s => s.typed + s.front), if S.any (fun s => s.typed ≥ 10 && s.front ≥ 2) then 1 else 0,
   mx (·.typedMin), mx (·.frontMin), mx (·.sumMin), if S.any (fun s => s.typedMin ≥ 10 && s.frontMin ≥ 2) then 1 else 0,
   mx (·.loss), b.kinds[3]!, b.kinds[4]!]

def line (S : List Stat) : String :=
  " ".intercalate (S.map fun s => s!"[L{s.loss} t{s.typed} f{s.front} tm{s.typedMin} fm{s.frontMin} sm{s.sumMin} k{s.kinds} sh{s.shared} or{s.outRd}]")

def bitOf (tt a b : Nat) : Nat := (tt >>> (2 * a + b)) % 2
def swapTT (tt : Nat) : Nat := bitOf tt 0 0 + 2 * bitOf tt 1 0 + 4 * bitOf tt 0 1 + 8 * bitOf tt 1 1

/-- Share split of gate `i` on its first input with earlier wire `y` (as `GrowMain.splitFirst`). -/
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

def split (n : Nat) (gs : Circ) (i y side : Nat) : Option Circ :=
  if side == 0 then splitFirst n gs i y else
  let (x, b, tt) := gs[i]!
  splitFirst n (gs.set i (b, x, swapTT tt)) i y

/-- Drop gates nobody reads that are not sorter outputs (repeat). -/
partial def prune (n w : Nat) (gs : Circ) : Circ :=
  let T := evalC n gs
  let F := full n
  let outs := (List.range w).flatMap fun l => [0, 1].map fun k => key F F (sortOut n w k l)
  match (List.range gs.length).reverse.find? fun i =>
      !outs.contains (key F F T[n + i]!) && !gs.any (fun g => g.1 == n + i || g.2.1 == n + i) with
  | none => gs
  | some i =>
    let sh := fun u => if u > n + i then u - 1 else u
    prune n w (gs.take i ++ (gs.drop (i + 1)).map fun (a, b, t) => (sh a, sh b, t))

/-- Re-derive gate `i` from another pair of earlier nodes (same function), then prune. -/
def rederive (n w : Nat) (gs : Circ) (i seed : Nat) : Option Circ :=
  let T := evalC n gs
  let opts := (List.range (n + i)).flatMap fun v => (List.range v).flatMap fun u =>
    ([1, 2, 4, 6, 7, 8, 9, 11, 13, 14].filter fun tt =>
      gateTable n tt T[u]! T[v]! == T[n + i]! && (u, v, tt) != gs[i]!).map fun tt => (u, v, tt)
  if opts.isEmpty then none else some (prune n w (gs.set i opts[seed % opts.length]!))

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def readCircs (path : String) : IO (Nat × List Circ) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let w ← IO.ofExcept (j.getObjValAs? Nat "w")
  let cs ← IO.ofExcept (j.getObjValAs? (Array (Array (Array Nat))) "circuits")
  return (w, cs.toList.map fun c => c.toList.map fun g => (g[0]!, g[1]!, g[2]!))

/-- Walk objective (smaller = better for the adversary), given the loss floor 12. -/
def objective (mode : Nat) (S : List Stat) : Nat :=
  let s := summary S
  if s[14]! < 12 then 1000 else
  match mode with
  | 0 => 100 * s[10]! + s[6]!      -- max over ties of rewired typed
  | 1 => 100 * s[11]! + s[7]!      -- max over ties of rewired frontier
  | _ => 100 * s[12]! + s[8]!      -- max over ties of rewired typed + frontier

public def main (args : List String) : IO Unit := do
  if args.head? == some "mut" then
    -- mut MODE ITERS SEED RMAX FILE IDX
    let mode := args[1]!.toNat!; let iters := args[2]!.toNat!; let mut seed := args[3]!.toNat!
    let rmax := args[4]!.toNat!
    let (w, cs) ← readCircs args[5]!
    let n := 2 * w
    let mut gs := cs[args[6]!.toNat!]!
    let mut cur := objective mode (stats n w gs)
    let mut best := cur
    IO.println s!"start r={gs.length} obj={cur} {line (stats n w gs)}"
    for it in [0:iters] do
      seed := lcg seed
      let i := (seed >>> 20) % gs.length
      seed := lcg seed
      -- bias: half of the proposals mask with a top-block literal or a low literal
      let y := if (seed >>> 45) % 2 == 0 then (seed >>> 8) % n else (seed >>> 8) % (n + i)
      let prop := if (seed >>> 52) % 2 == 0 then split n gs i y ((seed >>> 50) % 2) else rederive n w gs i (seed >>> 8)
      match prop with
      | none => pure ()
      | some g' =>
        if g'.length > rmax then continue
        let S := stats n w g'
        let o := objective mode S
        seed := lcg seed
        if o < cur || (o == cur && (seed >>> 30) % 3 == 0) || (o < cur + 150 && (seed >>> 30) % 40 == 0) then
          gs := g'; cur := o
          if o < best then
            best := o
            assert! isSorter n w gs
            IO.println s!"it {it} r={gs.length} obj={o} sum={summary S} {line S}"
            IO.println s!"circ {gs}"; (← IO.getStdout).flush
    IO.println s!"final r={gs.length} obj={cur} {line (stats n w gs)}"
    return
  let diag := (← IO.getEnv "DIAG").isSome
  let mut pools : List (String × Nat × List Circ) :=
    [3, 4, 5].flatMap fun m => [(s!"stdCirc {m}", m, [stdCirc m]), (s!"chainCirc {m}", m, [chainCirc m])]
  for path in args do
    let (w, cs) ← readCircs path
    if 3 ≤ w && w ≤ 5 then pools := pools ++ [(path, w, cs)]
  let names := ["loss@best", "typed@best", "front@best", "typedMin@best", "frontMin@best", "sumMin@best",
    "max typed", "max front", "max typed+front", "joint10+2", "max typedMin", "max frontMin", "max sumMin",
    "joint10+2 rewired", "max loss", "deadUntyped@best", "other@best"]
  let mut hist : Array (List (String × Nat)) := Array.replicate names.length []
  let mut tab : List (String × Nat) := []
  let mut tabR : List (String × Nat) := []
  let mut wmin : Array (Array Nat) := Array.replicate 6 (Array.replicate names.length 1000000)
  let mut mins : Array (Nat × String) := Array.replicate names.length (1000000, "")
  let mut total := 0
  for (name, w, cs) in pools do
    let n := 2 * w
    let mut idx := 0
    for gs in cs do
      assert! isSorter n w gs
      let S := stats n w gs
      let s := summary S
      total := total + 1
      for q in [0:names.length] do
        hist := hist.modify q (bump · (toString s[q]!))
        wmin := wmin.modify w fun a => a.modify q (min · s[q]!)
        if s[q]! < mins[q]!.1 then mins := mins.set! q (s[q]!, s!"{name}#{idx} r={gs.length}")
      tab := bump tab (if s[0]! ≤ 17 then s!"typed={s[1]!} untyped={s[0]! - s[1]!}" else "loss ≥ 18")
      if s[0]! == 13 then
        tabR := bump tabR s!"w={w} typed={s[1]!} frontier={s[2]!} deadUntyped={s[15]!} other={s[16]!}"
      if diag then IO.println s!"C {name}#{idx} w={w} r={gs.length} sum={s} {line S}"
      idx := idx + 1
    (← IO.getStdout).flush
  IO.println s!"circuits={total}"
  for q in [0:names.length] do
    IO.println s!"{names[q]!}: min={mins[q]!.1} at {mins[q]!.2}; hist={hist[q]!}"
  for w in [3, 4, 5] do
    IO.println s!"w={w} minima over circuits: {(List.range names.length).map fun q => (names[q]!, wmin[w]![q]!)}"
  IO.println "TABLE (natural derivation, tie vector of largest loss): typed, untyped = loss - typed -> circuits"
  for (k, v) in tab do IO.println s!"  {k}: {v}"
  IO.println "TABLE circuits with loss 13 at the best tie: w, typed, frontier, dead untyped, other -> circuits"
  for (k, v) in tabR do IO.println s!"  {k}: {v}"
