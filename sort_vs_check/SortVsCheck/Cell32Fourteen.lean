module

public import SortVsCheck.Chain27Four

/-!
# `SortFamBound 3 2 14`, unconditionally

`four8 : Four8` (Chain27Four.lean) discharges the hypothesis of
`sortFamBound_three_two_of_four8` (Cell33FourBridge.lean).
-/

@[expose] public section

namespace SortVsCheck

/-- **Proved:** three 2-bit keys need at least `14` classes. -/
theorem sortFamBound_three_two_fourteen : SortFamBound 3 2 14 :=
  sortFamBound_three_two_of_four8 four8

end SortVsCheck

#print axioms SortVsCheck.sortFamBound_three_two_fourteen
