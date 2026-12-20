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
