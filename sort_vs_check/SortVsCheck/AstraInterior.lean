module

public import SortVsCheck.AstraSum

/-! A width-three sorter with four local degeneracies on either middle tie.
The statements concern the computable tables in CircTest. -/

@[expose] public section
namespace SortVsCheck.CircTest

def astraInterior : List (Nat × Nat × Nat) :=
  [(0, 1, 6), (0, 1, 4), (0, 1, 8), (0, 1, 14), (4, 5, 4),
   (4, 5, 6), (2, 11, 6), (3, 6, 6), (11, 6, 6), (11, 6, 4),
   (14, 10, 2), (6, 10, 9), (12, 17, 8), (11, 10, 6), (13, 19, 8),
   (12, 13, 8), (18, 15, 6), (22, 21, 6), (23, 20, 6), (24, 16, 6),
   (6, 25, 2), (7, 26, 6), (11, 27, 8), (4, 28, 6), (5, 28, 6),
   (12, 27, 8), (13, 27, 8), (14, 27, 8), (12, 31, 6), (34, 33, 6),
   (32, 11, 6), (35, 36, 6), (13, 31, 6), (38, 33, 6), (32, 6, 6),
   (39, 40, 6)]

/-- All parents precede their gate. The full tables of inputs and gates are
distinct up to complement and none represents a constant. -/
def astraReduced (n : Nat) (gs : List (Nat × Nat × Nat)) : Bool :=
  let nodes := (evalC n gs).toList.map fun v => min v (full n ^^^ v)
  (gs.zipIdx.all fun (g,i) => g.1 < n+i && g.2.1 < n+i && g.2.2 < 16) &&
    !(nodes.contains 0) && nodes.eraseDups.length == n + gs.length

set_option maxHeartbeats 8000000 in
theorem astraInterior_tables :
    astraReduced 6 astraInterior = true ∧ isSorter 6 3 astraInterior = true ∧
    degCount 6 astraInterior 1 false = 4 ∧ degCount 6 astraInterior 1 true = 4 ∧
    astraRemaining 6 astraInterior 1 false = 25 ∧
    astraRemaining 6 astraInterior 1 true = 24 := by
  decide +kernel

end SortVsCheck.CircTest
