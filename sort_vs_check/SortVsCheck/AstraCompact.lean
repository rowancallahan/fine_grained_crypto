module

public import SortVsCheck.AstraAllPairs

/-! Exact all-pair losses for a width-three two-key sorter. -/

@[expose] public section
namespace SortVsCheck.CircTest

def astraCompact : List (Nat × Nat × Nat) :=
  [(0, 1, 8), (0, 1, 14), (3, 6, 6), (4, 8, 6), (5, 8, 6),
   (2, 10, 6), (0, 10, 6), (1, 10, 6), (11, 9, 8), (14, 13, 2),
   (13, 11, 4), (8, 15, 14), (16, 17, 6), (16, 8, 6), (17, 13, 6),
   (19, 10, 8), (21, 16, 6), (11, 20, 4), (12, 16, 4), (9, 23, 4),
   (12, 11, 2), (20, 24, 8), (18, 12, 14), (23, 24, 14), (26, 25, 2),
   (28, 23, 4), (19, 20, 6), (32, 17, 6), (33, 11, 6), (30, 10, 6),
   (35, 25, 6), (36, 12, 6), (37, 34, 6), (38, 28, 6), (16, 34, 6),
   (39, 40, 8), (13, 23, 6), (42, 18, 6), (43, 28, 6), (44, 27, 6),
   (45, 25, 6), (46, 10, 6), (47, 22, 6), (48, 12, 6), (49, 21, 6),
   (31, 45, 6), (51, 9, 6), (52, 24, 6), (53, 29, 6), (50, 54, 8),
   (2, 41, 6), (3, 41, 6), (4, 55, 6), (5, 55, 6)]

set_option maxHeartbeats 80000000 in
theorem astraCompact_tables :
    astraReduced 6 astraCompact = true ∧ isSorter 6 3 astraCompact = true ∧
    astraCompact.length = 54 ∧
    (evalC 6 astraCompact).toList.all (fun x => x % 2 == 0) = true ∧
    astraTies (astraRemaining 6 astraCompact) = [49, 49, 49, 49, 49, 49] := by
  decide +kernel

end SortVsCheck.CircTest
