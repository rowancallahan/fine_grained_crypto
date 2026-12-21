module

public import SortVsCheck.AstraAllPairs

/-! An 18-gate width-three two-key sorter with exact class loss 5 at both non-top pairs (both
tie values) and 7 at the top, found by care-set shrinking (`lake exe grow shrink 6 3 5 … 99`)
from `twenty_six_loss` (20 gates). -/

@[expose] public section
namespace SortVsCheck.CircTest

def nonTopFive18 : List (Nat × Nat × Nat) :=
  [(1, 0, 6), (4, 5, 6), (0, 6, 4), (8, 3, 6), (8, 6, 14), (1, 9, 6), (11, 2, 6), (11, 5, 6),
   (12, 13, 2), (14, 9, 6), (6, 15, 2), (1, 16, 6), (17, 12, 2), (2, 18, 6), (18, 3, 6),
   (17, 7, 2), (21, 4, 6), (22, 7, 6)]

set_option maxHeartbeats 80000000 in
theorem nonTopFive18_tables :
    astraReduced 6 nonTopFive18 = true ∧ isSorter 6 3 nonTopFive18 = true ∧
    nonTopFive18.length = 18 ∧
    (evalC 6 nonTopFive18).toList.all (fun x => x % 2 == 0) = true ∧
    astraTies (astraRemaining 6 nonTopFive18) = [11, 11, 13, 13, 13, 13] := by
  decide +kernel

end SortVsCheck.CircTest

#print axioms SortVsCheck.CircTest.nonTopFive18_tables
