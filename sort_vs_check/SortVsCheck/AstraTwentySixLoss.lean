module

public import SortVsCheck.AstraAllPairs

/-! Exact all-pair losses for a width-three two-key sorter. -/

@[expose] public section
namespace SortVsCheck.CircTest

def astraTwentySixLoss : List (Nat × Nat × Nat) :=
  [(0, 1, 8), (0, 1, 14), (1, 2, 6), (3, 6, 6), (8, 9, 6),
   (5, 9, 6), (1, 11, 6), (12, 8, 8), (11, 0, 6), (13, 14, 2),
   (12, 9, 14), (15, 16, 2), (11, 17, 6), (10, 18, 4), (2, 19, 6),
   (3, 19, 6), (4, 5, 6), (18, 22, 8), (4, 23, 6), (22, 24, 6)]

set_option maxHeartbeats 80000000 in
theorem astraTwentySixLoss_tables :
    astraReduced 6 astraTwentySixLoss = true ∧ isSorter 6 3 astraTwentySixLoss = true ∧
    astraTwentySixLoss.length = 20 ∧
    (evalC 6 astraTwentySixLoss).toList.all (fun x => x % 2 == 0) = true ∧
    astraTies (astraRemaining 6 astraTwentySixLoss) = [14, 14, 15, 15, 15, 15] := by
  decide +kernel

end SortVsCheck.CircTest
