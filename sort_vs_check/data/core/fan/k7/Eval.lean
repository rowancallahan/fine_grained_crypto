import SortVsCheck
open SortVsCheck.CircTest
def g36 : List (Nat × Nat × Nat) := [(0, 1, 8), (0, 1, 14), (0, 7, 6), (1, 7, 6), (2, 3, 6), (4, 5, 6), (6, 7, 6), (2, 6, 6), (3, 6, 6), (4, 6, 6), (17, 16, 4), (16, 17, 4), (18, 13, 8), (16, 13, 4), (15, 21, 4), (22, 19, 4), (20, 23, 14), (14, 24, 14), (14, 24, 7), (25, 11, 4), (11, 25, 4), (27, 26, 8), (11, 26, 4), (10, 30, 4), (31, 28, 4), (29, 32, 14), (33, 7, 6), (12, 34, 8), (2, 35, 6), (3, 35, 6), (13, 34, 8), (4, 38, 6), (5, 38, 6), (14, 34, 8), (6, 41, 6), (7, 41, 6)]
def g37 : List (Nat × Nat × Nat) := g36 ++ [(2, 4, 6)]
def blkLoss (gs : List (Nat × Nat × Nat)) (c0 c1 : Bool) : Nat :=
  classesOn 8 gs (full 8) - classesOn 8 gs (tieMask 8 0 c0 &&& tieMask 8 1 c1)
#eval (isSorter 8 4 g36, classesOn 8 g36 (full 8), (List.range 4).map fun j => (exactLoss 8 g36 j false, exactLoss 8 g36 j true),
  [blkLoss g36 false false, blkLoss g36 false true, blkLoss g36 true false, blkLoss g36 true true])
#eval (isSorter 8 4 g37, classesOn 8 g37 (full 8), (List.range 4).map fun j => (exactLoss 8 g37 j false, exactLoss 8 g37 j true),
  [blkLoss g37 false false, blkLoss g37 false true, blkLoss g37 true false, blkLoss g37 true true])
