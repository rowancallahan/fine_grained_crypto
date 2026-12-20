module

public import SortVsCheck.CircTest

/-! Small-case checks of the computable tests, by `decide +kernel` (kernel reduction; no `native_decide`). -/

namespace SortVsCheck.CircTest

/-- AND/OR is the one-bit two-key sorter. -/
example : isSorter 2 1 [(0, 1, 8), (0, 1, 14)] = true := by decide +kernel

/-- A 9-gate two-bit two-key sorter (from the SAT adversary run), and its tie counts. -/
def s22 : List (Nat × Nat × Nat) :=
  [(0, 1, 2), (2, 4, 4), (0, 1, 4), (3, 6, 4), (5, 7, 14), (0, 1, 14), (0, 1, 8), (2, 8, 6), (3, 11, 6)]

example : isSorter 4 2 s22 = true := by decide +kernel
example : maxDeg 4 2 s22 = 6 := by decide +kernel

/-- Not a sorter: the AND gate alone. -/
example : isSorter 2 1 [(0, 1, 8)] = false := by decide +kernel

end SortVsCheck.CircTest
