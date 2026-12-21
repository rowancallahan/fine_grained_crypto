module

public import SortVsCheck.AstraAllPairs

/-! Exact all-pair losses for a width-three two-key sorter. -/

@[expose] public section
namespace SortVsCheck.CircTest

def astraCareFive : List (Nat × Nat × Nat) :=
  [(0, 1, 8), (0, 1, 14), (3, 6, 6), (5, 8, 6), (1, 9, 6),
   (8, 10, 8), (2, 11, 6), (12, 9, 6), (13, 10, 8), (14, 8, 6),
   (0, 9, 6), (15, 16, 8), (17, 12, 6), (10, 8, 14), (13, 19, 6),
   (18, 20, 8), (2, 21, 6), (3, 21, 6), (17, 19, 6), (24, 8, 6),
   (25, 4, 6), (24, 26, 2), (27, 9, 6), (28, 26, 8), (4, 29, 6),
   (5, 29, 6)]

set_option maxHeartbeats 80000000 in
theorem astraCareFive_tables :
    astraReduced 6 astraCareFive = true ∧ isSorter 6 3 astraCareFive = true ∧
    astraCareFive.length = 26 ∧
    (evalC 6 astraCareFive).toList.all (fun x => x % 2 == 0) = true ∧
    astraTies (astraRemaining 6 astraCareFive) = [21, 21, 21, 21, 21, 21] := by
  decide +kernel

end SortVsCheck.CircTest
