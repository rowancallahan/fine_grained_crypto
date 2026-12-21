module

public import SortVsCheck.AstraAllPairs

/-! A 22-gate width-three two-key sorter with exact class loss 5 at all six ties, found by
care-set column replacement (`lake exe grow shrink`) from `astraCareFive` (26 gates). -/

@[expose] public section
namespace SortVsCheck.CircTest

def careFive22 : List (Nat × Nat × Nat) :=
  [(4, 5, 6), (1, 0, 14), (0, 1, 8), (8, 3, 6), (5, 9, 6), (10, 1, 6), (9, 11, 14), (0, 10, 6),
   (9, 11, 8), (12, 13, 4), (2, 12, 6), (10, 16, 6), (17, 14, 6), (17, 11, 8), (15, 19, 14),
   (10, 20, 6), (21, 18, 2), (22, 2, 6), (22, 3, 6), (21, 6, 2), (5, 25, 6), (25, 4, 6)]

set_option maxHeartbeats 80000000 in
theorem careFive22_tables :
    astraReduced 6 careFive22 = true ∧ isSorter 6 3 careFive22 = true ∧
    careFive22.length = 22 ∧
    (evalC 6 careFive22).toList.all (fun x => x % 2 == 0) = true ∧
    astraTies (astraRemaining 6 careFive22) = [17, 17, 17, 17, 17, 17] := by
  decide +kernel

end SortVsCheck.CircTest

#print axioms SortVsCheck.CircTest.careFive22_tables
