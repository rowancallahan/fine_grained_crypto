module

public import SortVsCheck.AstraAllPairs

/-! Exact middle-tie losses for a width-three two-key sorter. -/

@[expose] public section
namespace SortVsCheck.CircTest

def astraSmall : List (Nat × Nat × Nat) :=
  [(0, 1, 6), (0, 1, 4), (0, 1, 8), (0, 1, 14), (4, 5, 4),
   (4, 5, 6), (2, 7, 6), (3, 6, 6), (12, 13, 6), (12, 10, 6),
   (14, 15, 8), (10, 16, 6), (6, 17, 2), (7, 18, 6), (11, 19, 8),
   (4, 20, 6), (5, 20, 6), (19, 14, 8), (2, 23, 6), (3, 23, 6)]

set_option maxHeartbeats 20000000 in
theorem astraSmall_tables :
    astraReduced 6 astraSmall = true ∧ isSorter 6 3 astraSmall = true ∧
    astraSmall.length = 20 ∧
    (evalC 6 astraSmall).toList.all (fun x => x % 2 == 0) = true ∧
    astraTies (astraRemaining 6 astraSmall) = [12, 12, 15, 15, 13, 13] := by
  decide +kernel

end SortVsCheck.CircTest
