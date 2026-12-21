module

public import SortVsCheck.AstraAllPairs

/-! Exact all-pair losses for a width-three two-key sorter. -/

@[expose] public section
namespace SortVsCheck.CircTest

def astraSharedFive : List (Nat × Nat × Nat) :=
  [(0, 1, 8), (0, 1, 14), (3, 6, 6), (5, 8, 6), (0, 9, 6),
   (2, 9, 6), (4, 8, 6), (11, 12, 8), (1, 9, 6), (14, 11, 2),
   (15, 8, 6), (13, 14, 2), (8, 17, 14), (18, 14, 6), (16, 10, 6),
   (19, 20, 8), (21, 11, 6), (16, 22, 6), (23, 13, 4), (22, 18, 6),
   (25, 14, 8), (26, 18, 2), (27, 10, 4), (9, 28, 6), (22, 29, 6),
   (24, 30, 6), (27, 25, 6), (32, 23, 6), (31, 33, 8), (2, 34, 6),
   (3, 34, 6), (19, 11, 2), (12, 37, 4), (30, 38, 6), (26, 12, 6),
   (28, 40, 6), (39, 41, 8), (4, 42, 6), (5, 42, 6)]

set_option maxHeartbeats 80000000 in
theorem astraSharedFive_tables :
    astraReduced 6 astraSharedFive = true ∧ isSorter 6 3 astraSharedFive = true ∧
    astraSharedFive.length = 39 ∧
    (evalC 6 astraSharedFive).toList.all (fun x => x % 2 == 0) = true ∧
    astraTies (astraRemaining 6 astraSharedFive) = [34, 34, 34, 34, 34, 34] := by
  decide +kernel

end SortVsCheck.CircTest
