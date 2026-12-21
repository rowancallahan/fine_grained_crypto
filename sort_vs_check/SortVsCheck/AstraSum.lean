module

public import SortVsCheck.CircTest

/-! Width two is exceptional for the proposed sum of local tie counts.
This is a result about the computable tables only. -/

@[expose] public section
namespace SortVsCheck.CircTest

/-- The first circuit in data/core/twokey6/circuits/repo2/machine_2.json. -/
def astraTwo : List (Nat × Nat × Nat) :=
  [(0,1,14), (2,3,6), (0,4,6), (2,6,4), (1,6,4), (0,8,6), (3,9,4), (7,10,14), (5,11,6)]

set_option maxHeartbeats 2000000 in
theorem astraTwo_sum :
    isSorter 4 2 astraTwo = true ∧
    max (degCount 4 astraTwo 0 false) (degCount 4 astraTwo 0 true) = 6 ∧
    max (degCount 4 astraTwo 1 false) (degCount 4 astraTwo 1 true) = 5 := by
  decide +kernel

/-- Count nontrivial classes after a tie, using all primary inputs as free literals. -/
def astraRemaining (n : Nat) (gs : List (Nat × Nat × Nat)) (j : Nat) (c : Bool) : Nat :=
  let M := tieMask n j c
  let T := (evalC n gs).toList.map fun x => min (x &&& M) ((full n ^^^ x) &&& M)
  ((T.drop n).filter fun x => x != 0 && !(T.take n).contains x).eraseDups.length

set_option maxHeartbeats 4000000 in
theorem astraTwo_tables :
    isSorter 4 2 astraTwo = true ∧
    (List.range 2).map (fun j => astraTwo.length - min (astraRemaining 4 astraTwo j false)
      (astraRemaining 4 astraTwo j true)) = [6, 5] := by
  decide +kernel

/-- w3_19.json, zero-based index 277. -/
def astraWeak : List (Nat × Nat × Nat) :=
  [(3, 5, 6), (2, 3, 6), (0, 1, 14), (6, 7, 14), (2, 9, 6),
   (0, 1, 8), (8, 10, 6), (9, 12, 14), (4, 5, 6), (2, 11, 6),
   (0, 13, 6), (12, 15, 2), (16, 17, 6), (7, 18, 4), (2, 19, 6),
   (7, 20, 6), (14, 18, 4), (4, 22, 6), (14, 23, 6)]

set_option maxHeartbeats 4000000 in
theorem astraWeak_tables :
    isSorter 6 3 astraWeak = true ∧
    (List.range 3).map (fun j => max (degCount 6 astraWeak j false) (degCount 6 astraWeak j true)) =
      [5, 8, 5] ∧
    (List.range 3).map (fun j => astraWeak.length - min (astraRemaining 6 astraWeak j false)
      (astraRemaining 6 astraWeak j true)) = [6, 8, 5] := by
  decide +kernel

/-- w3_18.json, zero-based index 880. -/
def astraFlat : List (Nat × Nat × Nat) :=
  [(0, 1, 6), (3, 5, 6), (2, 3, 6), (4, 5, 6), (1, 6, 4),
   (7, 10, 6), (7, 8, 4), (11, 12, 6), (5, 13, 6), (1, 6, 14),
   (6, 14, 2), (1, 16, 6), (9, 17, 4), (8, 17, 4), (2, 19, 6),
   (5, 18, 6), (9, 21, 6), (3, 19, 6)]

set_option maxHeartbeats 4000000 in
theorem astraFlat_tables :
    isSorter 6 3 astraFlat = true ∧
    (List.range 3).map (fun j => max (degCount 6 astraFlat j false) (degCount 6 astraFlat j true)) =
      [6, 6, 6] ∧
    (List.range 3).map (fun j => astraFlat.length - min (astraRemaining 6 astraFlat j false)
      (astraRemaining 6 astraFlat j true)) = [6, 8, 6] := by
  decide +kernel

end SortVsCheck.CircTest
