module

/-!
# Computable circuit tests (two-key sorter, tie counts)

A circuit on `n` inputs is a list of gates `(a, b, tt)`: inputs are node indices (`0 … n-1` are the
input variables, `n + k` is gate `k`), `tt` is a 4-bit truth table indexed by `2 * va + vb`.
Truth tables over the `2^n` rows are `Nat` bitmasks (row `r`, input `i` = bit `i` of `r`).
Two-key convention (as in the Python scripts): variable `2 * l + k` is bit `l` (`0` = top) of key `k`.

* `degCount n gs j c`: gates with an input that is constant on the tie cube `a_j = b_j = c`, or whose
  two inputs are equal or complementary there. This is the Python `degsix.py` count `D_j(c)`.
* `isSorter n w gs`: every output bit of the two-key sorter (min and max, every level) is the table
  of some gate up to complement.

Link to the Lean semantics (`LocalDegen` on a `Theta.Der`): NOT proved here. `degCount` counts the
three `LocalDegen` kinds on the circuit's own gate list; the correspondence needs a bridge from
gate lists with `Nat` tables to `Der` with `BF` functions, which is not written.
-/

@[expose] public section
namespace SortVsCheck.CircTest

def full (n : Nat) : Nat := 2 ^ (2 ^ n) - 1

def inputTable (n i : Nat) : Nat :=
  (List.range (2 ^ n)).foldl (fun t r => if (r >>> i) % 2 = 1 then t ||| (1 <<< r) else t) 0

def gateTable (n tt x y : Nat) : Nat :=
  let F := full n
  let nx := F ^^^ x
  let ny := F ^^^ y
  (if (tt >>> 1) % 2 = 1 then nx &&& y else 0) |||
  (if (tt >>> 2) % 2 = 1 then x &&& ny else 0) |||
  (if (tt >>> 3) % 2 = 1 then x &&& y else 0) |||
  (if tt % 2 = 1 then nx &&& ny else 0)

/-- Tables of all nodes (inputs then gates). -/
def evalC (n : Nat) (gs : List (Nat × Nat × Nat)) : Array Nat :=
  gs.foldl (fun acc g => acc.push (gateTable n g.2.2 acc[g.1]! acc[g.2.1]!))
    ((List.range n).toArray.map (inputTable n))

/-- Rows of the tie cube `a_j = b_j = c`. -/
def tieMask (n j : Nat) (c : Bool) : Nat :=
  (List.range (2 ^ n)).foldl (fun t r =>
    if ((r >>> (2 * j)) % 2 = 1) = c ∧ ((r >>> (2 * j + 1)) % 2 = 1) = c then t ||| (1 <<< r) else t) 0

def constOn (M t : Nat) : Bool := (t &&& M == 0) || (t &&& M == M)

def degCount (n : Nat) (gs : List (Nat × Nat × Nat)) (j : Nat) (c : Bool) : Nat :=
  let T := evalC n gs
  let M := tieMask n j c
  (gs.filter fun g =>
    let x := T[g.1]!
    let y := T[g.2.1]!
    constOn M x || constOn M y || ((x ^^^ y) &&& M == 0) || ((x ^^^ y) &&& M == M)).length

/-- `max` over levels `j < w` and `c` of `degCount`. -/
def maxDeg (n w : Nat) (gs : List (Nat × Nat × Nat)) : Nat :=
  (List.range w).foldl (fun m j => max m (max (degCount n gs j false) (degCount n gs j true))) 0

/-- Value of key `k` (`w` bits, MSB = level 0) in row `r`. -/
def keyVal (w k r : Nat) : Nat :=
  (List.range w).foldl (fun v l => v * 2 + (r >>> (2 * l + k)) % 2) 0

/-- Output table: bit `l` of the minimum (`k = 0`) or maximum (`k = 1`). -/
def sortOut (n w k l : Nat) : Nat :=
  (List.range (2 ^ n)).foldl (fun t r =>
    let a := keyVal w 0 r
    let b := keyVal w 1 r
    let v := if k = 0 then min a b else max a b
    if (v >>> (w - 1 - l)) % 2 = 1 then t ||| (1 <<< r) else t) 0

def isSorter (n w : Nat) (gs : List (Nat × Nat × Nat)) : Bool :=
  let T := evalC n gs
  let gates := (T.toList.drop n)
  (List.range w).all fun l => [0, 1].all fun k =>
    let o := sortOut n w k l
    gates.any fun t => t == o || t == (full n ^^^ o)

end SortVsCheck.CircTest

namespace SortVsCheck.CircTest

/-- Rows with input `t` equal to `c`. -/
def varMask (n t : Nat) (c : Bool) : Nat :=
  (List.range (2 ^ n)).foldl (fun m r => if ((r >>> t) % 2 = 1) = c then m ||| (1 <<< r) else m) 0

/-- `x` and `y` agree up to complement on the rows `M`. -/
def eqOn (M x y : Nat) : Bool := ((x ^^^ y) &&& M == 0) || ((x ^^^ y) &&& M == M)

/-- `x` is constant or an input literal on the rows `M`. -/
def trivOn (n : Nat) (T : Array Nat) (M x : Nat) : Bool :=
  constOn M x || (List.range n).any fun i => eqOn M x T[i]!

/-- Gate `k` (node `n + k`) is degenerate on `M`: trivial there, or equal to one of its inputs. -/
def degenOn (n : Nat) (T : Array Nat) (M : Nat) (g : Nat × Nat × Nat) (k : Nat) : Bool :=
  let v := T[n + k]!
  trivOn n T M v || eqOn M v T[g.1]! || eqOn M v T[g.2.1]!

/-- Refined MaskedTopReader hypothesis for top variable `t ∈ {0, 1}` set to `c`, `t' = 1 - t`:
in the restricted circuit (non-degenerate gates), `t'` has exactly one direct reader, it is
XOR-type (`tt ∈ {6, 9}`), and no gate of the restricted circuit computes `± t'` on that cube
(gates that restrict to `± t'`, e.g. `a_0 ∨ b_0` under `a_0 := 0`, are degenerate and removed). -/
def maskedTopHyp (n : Nat) (gs : List (Nat × Nat × Nat)) (t : Nat) (c : Bool) : Bool :=
  let T := evalC n gs
  let M := varMask n t c
  let t' := 1 - t
  let alive := (gs.zipIdx).filter fun (g, k) => !degenOn n T M g k
  let readers := alive.filter fun (g, _) => eqOn M T[g.1]! T[t']! || eqOn M T[g.2.1]! T[t']!
  readers.length == 1 && (readers.all fun (g, _) => g.2.2 == 6 || g.2.2 == 9) &&
    !(alive.any fun (_, k) => eqOn M T[n + k]! T[t']!)

/-- Diagnostics for `maskedTopHyp`: (number of direct readers of `t'`, how many are XOR-type,
whether some gate computes `± t'`). -/
def maskedTopStats (n : Nat) (gs : List (Nat × Nat × Nat)) (t : Nat) (c : Bool) : Nat × Nat × Bool :=
  let T := evalC n gs
  let M := varMask n t c
  let t' := 1 - t
  let alive := (gs.zipIdx).filter fun (g, k) => !degenOn n T M g k
  let readers := alive.filter fun (g, _) => eqOn M T[g.1]! T[t']! || eqOn M T[g.2.1]! T[t']!
  (readers.length, (readers.filter fun (g, _) => g.2.2 == 6 || g.2.2 == 9).length,
    alive.any fun (_, k) => eqOn M T[n + k]! T[t']!)

/-- Classification of the gates degenerate under the tie `a_0 = b_0 = c`:
(constant input, twin input, other degenerate: trivial or equal to an input, non-local merge with
an earlier non-input node). -/
def tieClasses (n : Nat) (gs : List (Nat × Nat × Nat)) (c : Bool) : Nat × Nat × Nat × Nat :=
  let T := evalC n gs
  let M := tieMask n 0 c
  gs.zipIdx.foldl (fun (a, b, d, e) (g, k) =>
    let x := T[g.1]!
    let y := T[g.2.1]!
    let v := T[n + k]!
    if constOn M x || constOn M y then (a + 1, b, d, e)
    else if eqOn M x y then (a, b + 1, d, e)
    else if trivOn n T M v || eqOn M v x || eqOn M v y then (a, b, d + 1, e)
    else if (List.range (n + k)).any (fun u => u != g.1 && u != g.2.1 && eqOn M v T[u]!) then
      (a, b, d, e + 1)
    else (a, b, d, e)) (0, 0, 0, 0)

end SortVsCheck.CircTest

namespace SortVsCheck.CircTest

/-- In a `maskedTopHyp` case: the unique XOR reader `r` of `t'` (as a node) and its other input `h`. -/
def maskedReader (n : Nat) (gs : List (Nat × Nat × Nat)) (t : Nat) (c : Bool) : Nat × Nat :=
  let T := evalC n gs
  let M := varMask n t c
  let t' := 1 - t
  let alive := (gs.zipIdx).filter fun (g, k) => !degenOn n T M g k
  match alive.find? (fun (g, _) => eqOn M T[g.1]! T[t']! || eqOn M T[g.2.1]! T[t']!) with
  | some (g, k) => (n + k, if eqOn M T[g.1]! T[t']! then g.2.1 else g.1)
  | none => (0, 0)

/-- Role of a node relative to `r`, `h` and the top literals (`0`, `1`). -/
def role (n : Nat) (gs : List (Nat × Nat × Nat)) (r h x : Nat) : String :=
  if x < 2 then "top" else if x < n then "lit" else if x == r then "r" else if x == h then "h"
  else
    let g := gs[x - n]!
    if g.1 < 2 || g.2.1 < 2 then "topreader" else
    if g.1 == r || g.2.1 == r then "succ(r)" else
    if g.1 == h || g.2.1 == h then "succ(h)" else "g"

/-- Local shape of the gates degenerate under the top tie at `c`, relative to `r`, `h`. -/
def tieShape (n : Nat) (gs : List (Nat × Nat × Nat)) (t : Nat) (c : Bool) : List String :=
  let T := evalC n gs
  let M := tieMask n 0 c
  let (r, h) := maskedReader n gs t c
  let ro := role n gs r h
  let ks := gs.zipIdx.filterMap fun (g, k) =>
    let x := T[g.1]!
    let y := T[g.2.1]!
    let v := T[n + k]!
    if g.1 < 2 && g.2.1 < 2 then some "both-reader"
    else if g.1 < 2 || g.2.1 < 2 then
      some s!"{if g.2.2 == 6 || g.2.2 == 9 then "mask" else "and-reader"}(other={ro (if g.1 < 2 then g.2.1 else g.1)})"
    else if constOn M x || constOn M y then
      some s!"const-input({ro (if constOn M x then g.1 else g.2.1)};other={ro (if constOn M x then g.2.1 else g.1)})"
    else if eqOn M x y then
      some s!"twin({if ro g.1 ≤ ro g.2.1 then ro g.1 else ro g.2.1},{if ro g.1 ≤ ro g.2.1 then ro g.2.1 else ro g.1})"
    else if trivOn n T M v || eqOn M v x || eqOn M v y then some "other-local"
    else none
  ks.mergeSort (fun a b => decide (a ≤ b))

end SortVsCheck.CircTest

namespace SortVsCheck.CircTest

/-- In a `maskedTopHyp` case: some gate has inputs equal or complementary on the top tie cube,
one of them being `r` or a gate reading `r`. -/
def twinOnR (n : Nat) (gs : List (Nat × Nat × Nat)) (t : Nat) (c : Bool) : Bool :=
  let T := evalC n gs
  let M := tieMask n 0 c
  let (r, _) := maskedReader n gs t c
  let nearR : Nat → Bool := fun x => x == r || (x ≥ n && (gs[x - n]!.1 == r || gs[x - n]!.2.1 == r))
  gs.any fun g => g.1 ≥ 2 && g.2.1 ≥ 2 && eqOn M T[g.1]! T[g.2.1]! && (nearR g.1 || nearR g.2.1)

end SortVsCheck.CircTest

namespace SortVsCheck.CircTest

/-- Gate `k` is counted by `degCount` at the tie `(j, c)`. -/
def degAt (n : Nat) (T : Array Nat) (g : Nat × Nat × Nat) (j : Nat) (c : Bool) : Bool :=
  let M := tieMask n j c
  let x := T[g.1]!
  let y := T[g.2.1]!
  constOn M x || constOn M y || ((x ^^^ y) &&& M == 0) || ((x ^^^ y) &&& M == M)

/-- Best constant per pair (the `c` maximising `degCount`). -/
def bestC (n : Nat) (gs : List (Nat × Nat × Nat)) (j : Nat) : Bool :=
  decide (degCount n gs j true > degCount n gs j false)

/-- Per gate: its role and the number of pairs `j` (at the best `c`) under whose tie it is counted.
Role: `out` (computes a sorter output up to complement), `reads j` (reads an input of pair `j`),
`other`. -/
def perGate (n w : Nat) (gs : List (Nat × Nat × Nat)) : List (String × Nat) :=
  let T := evalC n gs
  let outs := (List.range w).flatMap fun l => [sortOut n w 0 l, sortOut n w 1 l]
  let cs := (List.range w).map fun j => bestC n gs j
  gs.zipIdx.map fun (g, k) =>
    let v := T[n + k]!
    let isOut := outs.any fun o => v == o || v == (full n ^^^ o)
    let rd := (List.range w).filter fun j => g.1 / 2 == j && g.1 < n || g.2.1 / 2 == j && g.2.1 < n
    let role := if isOut then "out" else if rd.isEmpty then "other" else s!"reads{rd.length}"
    (role, ((List.range w).filter fun j => degAt n T g j cs[j]!).length)

end SortVsCheck.CircTest

namespace SortVsCheck.CircTest

/-- Non-trivial gate classes on the rows `M` (inputs counted as free literals; same rule as
`astraRemaining`). -/
def classesOn (n : Nat) (gs : List (Nat × Nat × Nat)) (M : Nat) : Nat :=
  let T := (evalC n gs).toList.map fun x => min (x &&& M) ((full n ^^^ x) &&& M)
  ((T.drop n).filter fun x => x != 0 && !(T.take n).contains x).eraseDups.length

/-- Exact class loss under the tie `a_j = b_j = c`. -/
def exactLoss (n : Nat) (gs : List (Nat × Nat × Nat)) (j : Nat) (c : Bool) : Nat :=
  classesOn n gs (full n) - classesOn n gs (tieMask n j c)

end SortVsCheck.CircTest
