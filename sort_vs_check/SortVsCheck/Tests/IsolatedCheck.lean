import SortVsCheck.DeepSixRefute
/-! Test: frontierG gates of `deepFive4` at the deep levels (layout `2l + i` = bit `l` of key `i`). -/
open SortVsCheck.CircTest
def rowsTie (j c : Nat) : List Nat :=
  (List.range 256).filter fun r => r.testBit (2*j) == c.testBit 0 && r.testBit (2*j+1) == c.testBit 0
def deadT (t : Nat) (j c : Nat) : Bool :=
  let vs := (rowsTie j c).map fun r => t.testBit r
  vs.all (· == true) || vs.all (· == false)
/-- frontierG gates: gate i (node 8+i) not dead with a dead gate input. -/
def frontierG (j c : Nat) : List Nat :=
  let T := evalC 8 deepFive4
  (List.range 28).filter fun i =>
    let (a, b, _) := deepFive4[i]!
    !deadT T[8+i]! j c && ((a ≥ 8 && deadT T[a]! j c) || (b ≥ 8 && deadT T[b]! j c))
#eval [(2,0), (2,1), (3,0), (3,1)].map fun (j, c) => (j, c, frontierG j c)
#eval [(2,0), (2,1), (3,0), (3,1)].map fun (j, c) =>
  (j, c, (List.range 28).filter fun i => deadT (evalC 8 deepFive4)[8+i]! j c)
set_option maxHeartbeats 40000000 in
theorem deepFive4_no_frontier :
    frontierG 2 0 = [] ∧ frontierG 2 1 = [] ∧ frontierG 3 0 = [] ∧ frontierG 3 1 = [] := by
  decide +kernel
#print axioms deepFive4_no_frontier
