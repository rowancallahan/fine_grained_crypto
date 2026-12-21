module

public import SortVsCheck.AstraInterior

/-! Local counts stay below six for every pair of a single width-three sorter.
These are kernel checks on the computable tables. -/

@[expose] public section
namespace SortVsCheck.CircTest

def astraAllPairs : List (Nat × Nat × Nat) :=
  [(0, 3, 6), (2, 5, 6), (4, 1, 6), (0, 7, 6), (2, 8, 6),
   (4, 6, 6), (9, 11, 6), (9, 8, 6), (7, 13, 6), (13, 6, 6),
   (7, 15, 6), (12, 16, 6), (14, 11, 6), (17, 15, 6), (8, 7, 6),
   (15, 14, 6), (6, 20, 8), (6, 10, 8), (11, 20, 8), (11, 10, 8),
   (22, 18, 6), (26, 23, 6), (27, 24, 6), (28, 25, 6), (29, 21, 6),
   (30, 16, 6), (8, 21, 8), (8, 9, 8), (10, 21, 8), (10, 9, 8),
   (32, 8, 6), (36, 34, 6), (37, 33, 6), (38, 35, 6), (10, 31, 8),
   (16, 31, 8), (40, 31, 6), (42, 41, 6), (16, 21, 8), (34, 21, 6),
   (45, 44, 6), (39, 43, 6), (47, 10, 6), (48, 46, 6), (7, 19, 8),
   (7, 16, 8), (9, 19, 8), (9, 16, 8), (50, 8, 6), (54, 51, 6),
   (55, 52, 6), (56, 53, 6), (18, 49, 8), (6, 49, 8), (58, 49, 6),
   (60, 59, 6), (57, 61, 6), (62, 14, 6), (9, 63, 8), (17, 63, 8),
   (64, 7, 6), (66, 65, 6), (67, 9, 6), (67, 17, 6), (10, 63, 8),
   (16, 63, 8), (70, 8, 6), (72, 71, 6), (73, 10, 6), (73, 16, 6),
   (70, 20, 6), (76, 65, 6), (77, 17, 6), (77, 10, 6)]

def astraTies (f : Nat → Bool → Nat) : List Nat :=
  [f 0 false, f 0 true, f 1 false, f 1 true, f 2 false, f 2 true]

set_option maxHeartbeats 12000000 in
theorem astraAllPairs_tables :
    astraReduced 6 astraAllPairs = true ∧ isSorter 6 3 astraAllPairs = true ∧
    astraAllPairs.length = 74 ∧
    (evalC 6 astraAllPairs).toList.all (fun x => x % 2 == 0) = true ∧
    astraTies (degCount 6 astraAllPairs) = [5, 5, 5, 5, 5, 5] ∧
    astraTies (astraRemaining 6 astraAllPairs) = [51, 54, 49, 50, 50, 55] := by
  decide +kernel

end SortVsCheck.CircTest
