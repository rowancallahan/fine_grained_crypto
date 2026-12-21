module

public import SortVsCheck.CircTest

/-! `lake exe blockloss`: block-tie class loss `L(a)` (top `a` pairs tied to `c`) on long two-key
sorters, the standard `7m − 4` design and Astra's `8m − 4` masked chain (`data/astra/masked_chain.py`).

**Sampled.** Classes are counted on a sampled row set, not on all `2^(2m)` inputs. Rows: for every
first-differing position `p ∈ [0, m]` (`p = m`: equal keys) and every prefix fill (random, or the top
`a` levels tied to `c`, for each `a` in the list and `c ∈ {0,1}`), `K` rows with equal random prefix
above `p`, opposite bits at `p`, independent random bits below. The tied family is evaluated on the
sampled rows lying in the tie cube. At `m ≤ 5` the same code is also run on all rows (`exact`), to
compare against `CircTest.exactLoss`.

Layout as `CircTest`: variable `2l + k` is bit `l` (`0` = top) of key `k`; gate tables indexed `2·va + vb`. -/

open SortVsCheck.CircTest

abbrev Gate := Nat × Nat × Nat

/-- Standard design, `7m − 4` gates (LSB-first carry `s = [a ≤ b]`, XOR swap; top outputs from `a∧¬b`). -/
def stdCirc (m : Nat) : List Gate := Id.run do
  assert! m ≥ 2
  let mut gs : Array Gate := #[]
  let n := 2 * m
  let mut d : Array Nat := #[]
  for l in [0:m] do
    gs := gs.push (2*l, 2*l+1, 6); d := d.push (n + gs.size - 1)
  gs := gs.push (2*(m-1)+1, d[m-2]!, 14)
  let mut r := n + gs.size - 1
  let mut t0 := 0
  for i in [0:m-1] do
    let l := m - 2 - i
    gs := gs.push (2*l, 2*l+1, 4); let t := n + gs.size - 1
    if l == 0 then t0 := t
    if l < m - 2 then
      gs := gs.push (d[l]!, r, 14); r := n + gs.size - 1
    gs := gs.push (t, r, 2); r := n + gs.size - 1
  gs := gs.push (0, t0, 6); gs := gs.push (1, t0, 6)
  for l in [1:m] do
    gs := gs.push (d[l]!, r, 4); let e := n + gs.size - 1
    gs := gs.push (2*l, e, 6); gs := gs.push (2*l+1, e, 6)
  return gs.toList

/-- Astra's masked chain, `8w − 4` gates: line-by-line port of `masked_chain.circuit`. -/
def chainCirc (w : Nat) : List Gate := Id.run do
  assert! w ≥ 3
  let mut gs : Array Gate := #[]
  let n := 2 * w
  let g := fun (gs : Array Gate) (i j op : Nat) => (gs.push (i, j, op), n + gs.size)
  let (gs1, top) := g gs 0 1 8; gs := gs1
  let (gs1, _) := g gs 0 1 14; gs := gs1
  let (gs1, x) := g gs 1 2 6; gs := gs1
  let (gs1, y) := g gs 3 top 6; gs := gs1
  let (gs1, mask) := g gs x y 6; gs := gs1
  let mut parity := mask
  let mut pairs : Array (Nat × Nat × Nat) := #[]
  let last := 2 * w - 2
  let mut ii := 4
  while ii < last do
    let (gs1, diff) := g gs ii (ii+1) 6; gs := gs1
    let (gs1, p) := g gs diff parity 6; gs := gs1; parity := p
    pairs := pairs.push (ii, diff, parity)
    ii := ii + 2
  let mut low := last + 1
  for (i, _, par) in pairs.reverse do
    let (gs1, delta) := g gs (i+1) low 6; gs := gs1
    if i == 4 then
      let (gs1, l2) := g gs low y 6; gs := gs1; low := l2
    let (gs1, q) := g gs par delta 8; gs := gs1
    let (gs1, l2) := g gs low q 6; gs := gs1; low := l2
  let mut z := low
  if pairs.isEmpty then
    let (gs1, z2) := g gs low y 6; gs := gs1; z := z2
  let (gs1, u) := g gs 1 z 6; gs := gs1
  let (gs1, v) := g gs u x 8; gs := gs1
  let (gs1, z0) := g gs z 0 6; gs := gs1
  let (gs1, p) := g gs v z0 2; gs := gs1
  let (gs1, uy) := g gs u y 14; gs := gs1
  let (gs1, puy) := g gs p uy 2; gs := gs1
  let (gs1, less) := g gs z puy 6; gs := gs1
  for (i, diff) in #[(2, mask)] ++ pairs.map (fun (i, d, _) => (i, d)) do
    let (gs1, swap) := g gs diff less 4; gs := gs1
    let (gs1, _) := g gs i swap 6; gs := gs1
    let (gs1, _) := g gs (i+1) swap 6; gs := gs1
  let (gs1, diff) := g gs last (last+1) 6; gs := gs1
  let (gs1, swap) := g gs diff less 8; gs := gs1
  let (gs1, _) := g gs last swap 6; gs := gs1
  let (gs1, _) := g gs (last+1) swap 6; gs := gs1
  return gs.toList

/-- xorshift64. -/
def nextR (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13); let s := s ^^^ (s >>> 7); s ^^^ (s <<< 17)

/-- Sampled rows (each a `Nat` with `2m` bits). -/
def sampleRows (m K : Nat) (as : List Nat) (seed : UInt64) : Array Nat := Id.run do
  let fills : List (Nat × Bool) := (0, false) :: as.flatMap fun a => [(a, false), (a, true)]
  let mut s := seed
  let mut rows : Array Nat := #[]
  for p in [0:m+1] do
    for (a, c) in fills do
      for _ in [0:K] do
        let mut r := 0
        for l in [0:m] do
          s := nextR s; let b1 := s % 2 == 1; let b2 := (s >>> 1) % 2 == 1
          let (va, vb) :=
            if l < p then (let v := if l < a then c else b1; (v, v))
            else if l == p then (b1, !b1) else (b1, b2)
          if va then r := r ||| (1 <<< (2*l))
          if vb then r := r ||| (1 <<< (2*l+1))
        rows := rows.push r
  return rows

/-- Column tables over `rows`: node values as bitmasks (bit `i` = row `i`). -/
def evalRows (n : Nat) (rows : Array Nat) (gs : List Gate) : Array Nat :=
  let R := rows.size
  let F := 2 ^ R - 1
  let inp := (List.range n).toArray.map fun v =>
    (List.range R).foldl (fun t i => if (rows[i]! >>> v) % 2 = 1 then t ||| (1 <<< i) else t) 0
  gs.foldl (fun T (a, b, tt) =>
    let x := T[a]!; let y := T[b]!; let nx := F ^^^ x; let ny := F ^^^ y
    T.push ((if (tt >>> 1) % 2 = 1 then nx &&& y else 0) ||| (if (tt >>> 2) % 2 = 1 then x &&& ny else 0) |||
      (if (tt >>> 3) % 2 = 1 then x &&& y else 0) ||| (if tt % 2 = 1 then nx &&& ny else 0))) inp

def keyOf (m k r : Nat) : Nat := (List.range m).foldl (fun v l => v * 2 + (r >>> (2*l + k)) % 2) 0

/-- Expected sorter output columns on `rows`, `(min, max)` bit `l`. -/
def outCols (m : Nat) (rows : Array Nat) : Array (Nat × Nat) :=
  (List.range m).toArray.map fun l =>
    (List.range rows.size).foldl (fun (t0, t1) i =>
      let a := keyOf m 0 rows[i]!; let b := keyOf m 1 rows[i]!
      let bit := fun v => (v >>> (m - 1 - l)) % 2 = 1
      (if bit (min a b) then t0 ||| (1 <<< i) else t0, if bit (max a b) then t1 ||| (1 <<< i) else t1)) (0, 0)

/-- Rows in the tie cube of the top `a` pairs at value `c`. -/
def tieRows (rows : Array Nat) (a : Nat) (c : Bool) : Nat :=
  (List.range rows.size).foldl (fun t i =>
    if (List.range a).all fun l => ((rows[i]! >>> (2*l)) % 2 = 1) = c ∧ ((rows[i]! >>> (2*l+1)) % 2 = 1) = c
    then t ||| (1 <<< i) else t) 0

/-- Structural level support of every node (bit `l` = depends on pair `l`). -/
def support (n : Nat) (gs : List Gate) : Array Nat :=
  gs.foldl (fun S (a, b, _) => S.push (S[a]! ||| S[b]!)) ((List.range n).toArray.map fun v => 1 <<< (v / 2))

/-- Normalised class key of `x` on rows `M`, or `none` if trivial (constant or a literal). -/
def key (F M : Nat) (inps : List Nat) (x : Nat) : Option Nat :=
  let k := fun x => min (x &&& M) ((F ^^^ x) &&& M)
  let v := k x
  if v == 0 || inps.any (fun i => k i == v) then none else some v

structure Loss where
  full : Nat
  tied : Nat
  triv : List (String × Nat)
  merge : List (String × Nat)

def bump (l : List (String × Nat)) (s : String) : List (String × Nat) :=
  if l.any (·.1 == s) then l.map fun (t, k) => if t == s then (t, k + 1) else (t, k) else l ++ [(s, 1)]

/-- Block-tie loss on the given tables, with lost classes attributed to roles:
`topout` (sorter output at level `< a`), `topblk` (support inside the block, not an output),
`lowout` (sorter output at level `≥ a`), `mixed` (carry/selector: support meets both). -/
def blockLoss (m : Nat) (T : Array Nat) (sup : Array Nat) (outs : Array (Nat × Nat)) (F M a : Nat) : Loss :=
  Id.run do
  let n := 2 * m
  let inps := (T.toList.take n)
  let blk := 2 ^ a - 1
  let role := fun (idx : Nat) =>
    let x := T[idx]!
    let lvl := (List.range m).find? fun l => let (o0, o1) := outs[l]!; x == o0 || x == o1 || x == F ^^^ o0 || x == F ^^^ o1
    match lvl with
    | some l => if l < a then "topout" else "lowout"
    | none => if sup[idx]! &&& blk == sup[idx]! then "topblk" else "mixed"
  -- full classes: key → first gate index
  let mut fullK : Array (Nat × Nat) := #[]
  for i in [n:T.size] do
    match key F F inps T[i]! with
    | some k => if !(fullK.any (·.1 == k)) then fullK := fullK.push (k, i)
    | none => pure ()
  let mut triv : List (String × Nat) := []
  let mut merge : List (String × Nat) := []
  let mut tiedK : Array Nat := #[]
  for (_, i) in fullK do
    match key F M inps T[i]! with
    | none => triv := bump triv (role i)
    | some k => if tiedK.contains k then merge := bump merge (role i) else tiedK := tiedK.push k
  return ⟨fullK.size, tiedK.size, triv, merge⟩

def checkSorter (m : Nat) (T : Array Nat) (outs : Array (Nat × Nat)) (F : Nat) : Bool :=
  let gates := T.toList.drop (2 * m)
  outs.all fun (o0, o1) => [o0, o1].all fun o => gates.any fun t => t == o || t == F ^^^ o

def popcnt (M : Nat) : Nat := (Nat.toDigits 2 M).count '1'

def runOne (name : String) (m : Nat) (gs : List Gate) (rows : Array Nat) (as : List Nat) (tag : String) : IO Unit := do
  let n := 2 * m
  let T := evalRows n rows gs
  let F := 2 ^ rows.size - 1
  let outs := outCols m rows
  assert! checkSorter m T outs F
  let sup := support n gs
  IO.println s!"{name} m={m} gates={gs.length} rows={rows.size} ({tag})"
  for a in as.filter (· < m) do
    for c in [false, true] do
      let M := tieRows rows a c
      let L := blockLoss m T sup outs F M a
      let loss := L.full - L.tied
      IO.println s!"  a={a} c={if c then 1 else 0} tieRows={popcnt M} full={L.full} tied={L.tied} loss={loss} perBit={(loss * 100 / a).toFloat / 100} triv={L.triv} merge={L.merge}"

public def main (args : List String) : IO Unit := do
  let K := (args.head? >>= String.toNat?).getD 3
  let as := [1, 2, 4, 8, 16]
  -- validation at small m: exact (all rows) vs CircTest.exactLoss at a = 1, and sampled
  for m in [4, 5] do
    for (name, gs) in [("std", stdCirc m), ("chain", chainCirc m)] do
      assert! isSorter (2*m) m gs
      assert! (name == "std" && gs.length == 7*m - 4) || (name == "chain" && gs.length == 8*m - 4)
      let all := (List.range (2 ^ (2*m))).toArray
      runOne name m gs all [1, 2, 4] "exact, all rows"
      IO.println s!"  CircTest.exactLoss a=1: c=0 {exactLoss (2*m) gs 0 false}, c=1 {exactLoss (2*m) gs 0 true}"
      runOne name m gs (sampleRows m K [1, 2, 4] 0x9E3779B97F4A7C15) [1, 2, 4] "sampled"
  for m in [16, 32, 64, 128] do
    let rows := sampleRows m K as 0x9E3779B97F4A7C15
    runOne "std" m (stdCirc m) rows as "sampled"
    runOne "chain" m (chainCirc m) rows as "sampled"
