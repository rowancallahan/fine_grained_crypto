module

/-!
# Computable `D_j(c)` for concrete two-key sorter circuits (test layer)

A gate is `(u, v, f10, f01, f11)`: inputs are earlier nodes (`< n` are the variables), value
`f10·u¬v ∨ f01·¬uv ∨ f11·uv` (normal, `f(0,0) = 0`), as in `data/core/crazy/lib.py`.
Variable `level * 2 + key`, level `0` = top. Truth tables are `Nat` bit masks over `2 ^ n` rows.

`dCount n gs j c` counts the gates that are locally degenerate under `a_j = b_j = c`:
an input whose restriction is constant, or two inputs whose restrictions are equal or
complementary. This is the syntactic count of `LocalDegen` (the variables `a_j, b_j` are
constant inputs). Everything is checked with `decide`; nothing here is used by a proof.
-/

@[expose] public section
namespace SortVsCheck.DegCount

abbrev Gate := Nat × Nat × Bool × Bool × Bool

def full (n : Nat) : Nat := 2 ^ (2 ^ n) - 1

def inTT (n i : Nat) : Nat :=
  (List.range (2 ^ n)).foldl (fun acc r => if r.testBit i then acc ||| (1 <<< r) else acc) 0

def gateTT (F x y : Nat) (f10 f01 f11 : Bool) : Nat :=
  (if f10 then x &&& (F ^^^ y) else 0) ||| (if f01 then (F ^^^ x) &&& y else 0) |||
    (if f11 then x &&& y else 0)

/-- Truth tables of all nodes: variables, then gates. -/
def evalC (n : Nat) (gs : List Gate) : List Nat :=
  gs.foldl (fun tts (u, v, f10, f01, f11) =>
    tts ++ [gateTT (full n) (tts.getD u 0) (tts.getD v 0) f10 f01 f11])
    ((List.range n).map (inTT n))

/-- Rows with `a_j = b_j = c`. -/
def tieMask (n j : Nat) (c : Bool) : Nat :=
  (List.range (2 ^ n)).foldl (fun acc r =>
    if r.testBit (2 * j) == c && r.testBit (2 * j + 1) == c then acc ||| (1 <<< r) else acc) 0

def constOn (M t : Nat) : Bool := (t &&& M) == 0 || (t &&& M) == M

def degenGate (M : Nat) (tts : List Nat) (g : Gate) : Bool :=
  let x := tts.getD g.1 0
  let y := tts.getD g.2.1 0
  constOn M x || constOn M y || constOn M (x ^^^ y)

def dCount (n : Nat) (gs : List Gate) (j : Nat) (c : Bool) : Nat :=
  let tts := evalC n gs
  (gs.filter (degenGate (tieMask n j c) tts)).length

/-- Max over `c` of `D_j(c)`, for each pair `j < w`. -/
def dTable (w : Nat) (gs : List Gate) : List Nat :=
  (List.range w).map fun j => max (dCount (2 * w) gs j false) (dCount (2 * w) gs j true)

/-- Key `k` of row `r` (top bit first). -/
def key (w r k : Nat) : Nat :=
  (List.range w).foldl (fun acc l => acc * 2 + (if r.testBit (2 * l + k) then 1 else 0)) 0

/-- Output `(level l, rank k)` of the two-key sorter (`k = 0`: min). -/
def sortOut (w l k : Nat) : Nat :=
  (List.range (2 ^ (2 * w))).foldl (fun acc r =>
    let a := key w r 0
    let b := key w r 1
    let s := if k == 0 then min a b else max a b
    if s.testBit (w - 1 - l) then acc ||| (1 <<< r) else acc) 0

/-- Every sorter output is a node of the circuit, up to complement. -/
def sorts (w : Nat) (gs : List Gate) : Bool :=
  let tts := evalC (2 * w) gs
  (List.range w).all fun l => [0, 1].all fun k =>
    let o := sortOut w l k
    tts.contains o || tts.contains (full (2 * w) ^^^ o)

/-! ### Case classification for the top pair (variables `0`, `1`) -/

def isTop (u : Nat) : Bool := u == 0 || u == 1
def bothR (g : Gate) : Bool := isTop g.1 && isTop g.2.1
def readsTop (g : Gate) : Bool := isTop g.1 || isTop g.2.1
def xorType (g : Gate) : Bool := g.2.2.1 && g.2.2.2.1 && !g.2.2.2.2

def swapRow (r : Nat) : Nat :=
  if r.testBit 0 == r.testBit 1 then r else r ^^^ 3

def symTop (n t : Nat) : Bool :=
  (List.range (2 ^ n)).all fun r => t.testBit r == t.testBit (swapRow r)

/-- Gate index (not node) computing `t` up to complement. -/
def gateOf (n : Nat) (tts : List Nat) (t : Nat) : Option Nat :=
  (List.range (tts.length - n)).find? fun i =>
    tts.getD (n + i) 0 == t || tts.getD (n + i) 0 == (full n ^^^ t)

def hasSucc (n : Nat) (gs : List Gate) (i : Nat) : Bool :=
  gs.any fun g => g.1 == n + i || g.2.1 == n + i

/-- `(AND both-reader, OR both-reader, i0 both-reader, AND has successor, OR has successor,
#XOR-type single readers, #AND-type single readers, D_top(0), D_top(1))`. -/
def topCase (w : Nat) (gs : List Gate) : List Nat :=
  let n := 2 * w
  let tts := evalC n gs
  let ia := (gateOf n tts (sortOut w 0 0)).getD 999
  let io := (gateOf n tts (sortOut w 0 1)).getD 999
  let i0 := ((List.range gs.length).find? fun i => !symTop n (tts.getD (n + i) 0)).getD 999
  let b (x : Bool) : Nat := if x then 1 else 0
  let single := gs.filter fun g => readsTop g && !bothR g
  [b (bothR (gs.getD ia (0, 0, false, false, false))), b (bothR (gs.getD io (0, 0, false, false, false))),
   b (bothR (gs.getD i0 (0, 0, false, false, false))), b (hasSucc n gs ia), b (hasSucc n gs io),
   (single.filter xorType).length, (single.filter fun g => !xorType g).length,
   dCount n gs 0 false, dCount n gs 0 true]

/-! ### The repository circuits (`machine/circuits/sort_2_{2,3}.json`) -/

def T : Bool := true
def F : Bool := false

def sort22 : List Gate :=
  [(0,1,T,T,T), (2,3,T,T,F), (0,4,T,T,F), (2,6,T,F,F), (1,6,T,F,F), (0,8,T,T,F), (3,9,T,F,F),
   (7,10,T,T,T), (5,11,T,T,F)]

def sort23 : List Gate :=
  [(0,1,T,T,F), (2,3,T,T,F), (4,5,T,T,F), (2,3,T,F,F), (5,7,T,T,T), (9,10,F,T,F), (0,1,T,F,F),
   (6,11,T,T,T), (12,13,F,T,F), (0,12,T,T,F), (1,12,T,T,F), (7,14,T,F,F), (2,17,T,T,F),
   (3,17,T,T,F), (8,14,T,F,F), (4,20,T,T,F), (5,20,T,T,F)]

/-- Nine optimal 9-gate `SORT(2,2)` circuits whose top pair has `max_c D ≤ 5`
(solver enumeration, `data/core/twokey6/top5.py w2 25`). -/
def w2top5 : List (List Gate) :=
  [[(2,3,T,T,F), (0,1,F,F,T), (0,1,T,T,T), (0,2,T,T,F), (1,4,F,F,T), (2,8,T,T,F), (4,7,T,F,F), (9,10,T,T,T), (4,11,T,T,F)],
   [(2,3,T,T,F), (0,2,T,T,F), (4,5,T,F,F), (1,4,F,T,F), (2,7,T,T,F), (6,8,F,T,F), (4,9,T,T,F), (0,1,F,F,T), (0,1,T,T,T)],
   [(2,3,T,T,F), (1,2,T,T,F), (0,4,F,T,F), (4,5,F,F,T), (2,6,T,T,F), (7,8,T,T,T), (4,9,T,T,F), (0,1,T,T,T), (0,1,F,F,T)],
   [(2,3,T,T,F), (0,1,T,T,T), (0,2,T,T,F), (4,6,T,F,F), (1,4,F,F,T), (3,8,T,T,F), (7,9,F,T,F), (0,1,F,F,T), (4,10,T,T,F)],
   [(1,3,T,T,F), (2,3,T,T,F), (4,5,F,T,F), (0,5,F,T,F), (2,7,T,T,F), (6,8,T,T,T), (0,1,F,F,T), (0,1,T,T,T), (5,9,T,T,F)],
   [(2,3,T,T,F), (0,4,F,T,F), (3,5,T,T,F), (1,3,T,T,F), (4,7,T,F,F), (6,8,T,F,F), (4,9,T,T,F), (0,1,F,F,T), (0,1,T,T,T)],
   [(2,3,T,T,F), (0,4,F,T,F), (1,4,F,F,T), (3,6,T,T,F), (3,5,T,T,F), (7,8,F,F,T), (4,9,T,T,F), (0,1,T,T,T), (0,1,F,F,T)],
   [(2,3,T,T,F), (1,4,F,F,T), (0,3,T,T,F), (3,5,T,T,F), (4,6,F,F,T), (7,8,T,F,F), (0,1,F,F,T), (0,1,T,T,T), (4,9,T,T,F)],
   [(0,3,T,T,F), (2,3,T,T,F), (1,5,F,T,F), (4,5,F,F,T), (3,6,T,T,F), (7,8,T,T,T), (0,1,F,F,T), (0,1,T,T,T), (5,9,T,T,F)]]

/-! ### Kernel-checked tests -/

theorem sort22_ok : sorts 2 sort22 = true := by decide +kernel
theorem sort22_table : dTable 2 sort22 = [6, 5] := by decide +kernel
theorem sort22_case : topCase 2 sort22 = [0, 1, 0, 1, 1, 2, 1, 6, 6] := by decide +kernel

/-- The thin case at width 2: `a∧b`, `a∨b` both-readers without successors, the first
non-symmetric gate a single reader, one XOR-type and one AND-type single reader;
top `D = 5` (at `c = 0`) and `4` (at `c = 1`). -/
theorem w2_thin_ok : sorts 2 (w2top5.getD 0 []) = true := by decide +kernel
theorem w2_thin_case : topCase 2 (w2top5.getD 0 []) = [1, 1, 0, 0, 0, 1, 1, 5, 4] := by
  decide +kernel

/-- Width 3, the repository optimal circuit: case B (neither `a∧b` nor `a∨b` is a both-reader;
the first non-symmetric gate `a∧¬b` is), top `D = 6`, middle `7`, bottom `6`. -/
theorem sort23_table : dTable 3 sort23 = [6, 7, 6] := by decide +kernel
theorem sort23_case : topCase 3 sort23 = [0, 0, 1, 0, 0, 2, 0, 6, 6] := by decide +kernel

end SortVsCheck.DegCount
