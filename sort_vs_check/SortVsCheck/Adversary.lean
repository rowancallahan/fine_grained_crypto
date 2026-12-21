module

public import SortVsCheck.CircTest

/-! Computable top-block (levels 0, 1) counts for a two-key sorter given as a `CircTest` gate list.

The circuit's class list (first occurrence of each non-trivial class, in gate order) with the gate's
own inputs is its *natural derivation*. At a tie vector `(c0, c1)`, per class: `lost` (trivial on the
cube or equal up to complement to an earlier class there), `dead` (constant there), typed (= lost and
block output / block swap `out ⊕ literal` / reads a block literal), frontier (not dead, a class input
dead). The `*Min` counts minimise per class over ALL input pairs (earlier classes or literals) of which
the class is a function: every such choice is again a derivation of the same family (same order).
These mirror `typedLost` / `frontierB` of `TopBlock.lean`; the bridge to `Der` is NOT proved. -/

@[expose] public section
namespace SortVsCheck.Adv
open SortVsCheck.CircTest

abbrev Circ := List (Nat × Nat × Nat)

def key (F M x : Nat) : Nat := min (x &&& M) ((F ^^^ x) &&& M)

/-- Wire tables (`n` literals, then one normalised table per class) and natural inputs (wire ids). -/
def derOf (n : Nat) (gs : Circ) : Array Nat × Array (Nat × Nat) := Id.run do
  let F := full n
  let T := evalC n gs
  let mut tabs := (T.extract 0 n).map (key F F)
  let mut wire : Array Nat := (List.range n).toArray
  let mut ins : Array (Nat × Nat) := #[]
  for (a, b, _) in gs do
    let k := key F F T[wire.size]!
    match (List.range tabs.size).find? (fun j => tabs[j]! == k) with
    | some j => wire := wire.push j
    | none =>
      if k == 0 then wire := wire.push 1000000 else
        wire := wire.push tabs.size; tabs := tabs.push k; ins := ins.push (wire[a]!, wire[b]!)
  return (tabs, ins)

/-- `g` is a Boolean function of `(x, y)`. -/
def fnOf (F g x y : Nat) : Bool :=
  [x, F ^^^ x].all fun p => [y, F ^^^ y].all fun q => p &&& q &&& g == 0 || p &&& q &&& (F ^^^ g) == 0

/-- All input pairs (wire ids `u < v`) of class `i` (wire `n + i`). -/
def pairsOf (n : Nat) (tabs : Array Nat) (i : Nat) : List (Nat × Nat) :=
  let F := full n
  (List.range (n + i)).flatMap fun v => ((List.range v).filter fun u =>
    fnOf F tabs[n + i]! tabs[u]! tabs[v]!).map fun u => (u, v)

structure Stat where
  loss : Nat
  /-- natural derivation: typed, frontier -/
  typed : Nat
  front : Nat
  /-- rewired minima: typed, frontier, typed + frontier -/
  typedMin : Nat
  frontMin : Nat
  sumMin : Nat
  /-- natural: lost outputs, swaps (non-output), readers (non-out/swap), dead untyped, other untyped -/
  kinds : List Nat
  /-- natural: classes reading a level-0 and a level-1 literal; outputs/swaps that read a block literal -/
  shared : Nat
  outRd : Nat
deriving Repr, Inhabited

def cnt (l : List Bool) : Nat := l.count true

/-- Counts at the tie vector `(c0, c1)` on levels 0, 1; `P` = `pairsOf` per class. -/
def stat (n w : Nat) (tabs : Array Nat) (ins : Array (Nat × Nat)) (P : Array (List (Nat × Nat)))
    (c0 c1 : Bool) : Stat :=
  let F := full n
  let M := tieMask n 0 c0 &&& tieMask n 1 c1
  let rk := tabs.map (key F M)
  let k := ins.size
  let dead := fun u => rk[u]! == 0
  let lost := fun i => dead (n + i) || (rk.extract 0 (n + i)).contains rk[n + i]!
  let outs := [0, 1].flatMap fun l => [0, 1].map fun r => sortOut n w r l
  let isOut := fun i => outs.any fun o => key F F o == tabs[n + i]!
  let isSwap := fun i => outs.any fun o => (List.range 4).any fun v => key F F (o ^^^ tabs[v]!) == tabs[n + i]!
  let lit := fun (p : Nat × Nat) => p.1 < 4 || p.2 < 4
  let dg := fun (p : Nat × Nat) => (p.1 ≥ n && dead p.1) || (p.2 ≥ n && dead p.2)
  let I := List.range k
  let os := fun i => isOut i || isSwap i
  let ty := fun i => lost i && (os i || lit ins[i]!)
  let fr := fun i => !dead (n + i) && dg ins[i]!
  { loss := cnt (I.map lost)
    typed := cnt (I.map ty)
    front := cnt (I.map fr)
    typedMin := cnt (I.map fun i => lost i && (os i || P[i]!.all lit))
    frontMin := cnt (I.map fun i => !dead (n + i) && P[i]!.all dg)
    sumMin := cnt (I.map fun i => lost i && (os i ||
      P[i]!.all fun p => lit p || (!dead (n + i) && dg p)))
    kinds := [cnt (I.map fun i => lost i && isOut i), cnt (I.map fun i => lost i && !isOut i && isSwap i),
      cnt (I.map fun i => lost i && !os i && lit ins[i]!),
      cnt (I.map fun i => lost i && !ty i && dead (n + i)),
      cnt (I.map fun i => lost i && !ty i && !dead (n + i) && !fr i)]
    shared := cnt (I.map fun i => let (u, v) := ins[i]!; (u < 2 && 2 ≤ v && v < 4) || (v < 2 && 2 ≤ u && u < 4))
    outRd := cnt (I.map fun i => os i && lit ins[i]!) }

/-- The four top-block stats, tie vectors `(c0, c1) = (0,0), (1,0), (0,1), (1,1)`. -/
def stats (n w : Nat) (gs : Circ) : List Stat :=
  let (tabs, ins) := derOf n gs
  let P := ((List.range ins.size).map (pairsOf n tabs)).toArray
  [(false, false), (true, false), (false, true), (true, true)].map fun (c0, c1) => stat n w tabs ins P c0 c1

end SortVsCheck.Adv
