module

public import SortVsCheck.AstraAllPairs

/-! Exact all-pair losses for a width-four two-key sorter. -/

@[expose] public section
namespace SortVsCheck.CircTest

def astraFourMask : List (Nat × Nat × Nat) :=
  [(0, 1, 8), (0, 1, 14), (1, 2, 6), (3, 8, 6), (10, 11, 6),
   (4, 5, 6), (13, 12, 6), (5, 7, 6), (7, 11, 6), (14, 15, 8),
   (16, 17, 6), (1, 18, 6), (19, 10, 8), (18, 0, 6), (20, 21, 2),
   (19, 11, 14), (22, 23, 2), (18, 24, 6), (12, 25, 4), (2, 26, 6),
   (3, 26, 6), (13, 25, 4), (4, 29, 6), (5, 29, 6), (6, 7, 6),
   (32, 25, 8), (6, 33, 6), (7, 33, 6)]

set_option maxHeartbeats 80000000 in
theorem astraFourMask_tables :
    astraReduced 8 astraFourMask = true ∧ isSorter 8 4 astraFourMask = true ∧
    astraFourMask.length = 28 ∧
    (evalC 8 astraFourMask).toList.all (fun x => x % 2 == 0) = true ∧
    (List.range 4).flatMap (fun j => [astraRemaining 8 astraFourMask j false, astraRemaining 8 astraFourMask j true]) = [22, 22, 23, 23, 22, 22, 22, 22] := by
  decide +kernel

end SortVsCheck.CircTest
