module

public import SortVsCheck.AstraAllPairs

/-! Exact all-pair losses for a width-three two-key sorter. -/

@[expose] public section
namespace SortVsCheck.CircTest

def astraCareSix : List (Nat × Nat × Nat) :=
  [(0, 1, 8), (0, 1, 14), (1, 2, 6), (3, 6, 6), (5, 9, 6),
   (1, 10, 6), (11, 9, 4), (0, 10, 6), (8, 9, 6), (14, 11, 14),
   (15, 8, 6), (13, 16, 8), (12, 17, 6), (8, 18, 6), (19, 10, 6),
   (20, 14, 8), (2, 21, 6), (3, 21, 6), (4, 5, 6), (18, 4, 6),
   (24, 25, 8), (4, 26, 6), (5, 26, 6)]

set_option maxHeartbeats 80000000 in
theorem astraCareSix_tables :
    astraReduced 6 astraCareSix = true ∧ isSorter 6 3 astraCareSix = true ∧
    astraCareSix.length = 23 ∧
    (evalC 6 astraCareSix).toList.all (fun x => x % 2 == 0) = true ∧
    astraTies (astraRemaining 6 astraCareSix) = [17, 17, 18, 18, 17, 17] := by
  decide +kernel

end SortVsCheck.CircTest
