module

public import SortVsCheck.Tiny.Sort22b
public meta import SortVsCheck.Tiny.Sort22b

/-!
# Native check of the two-key 2-bit search (NOT a kernel proof)

`native_decide`-checked (compiled code, extra axiom `Lean.ofReduceBool`): the gate-list search of
`SortVsCheck/Tiny/Sort22b.lean` succeeds for 7 gates in total (so `TwoKeyN 2 8`). The 8-gate search (`TwoKeyN 2 9`) has about
60 times as many nodes and was only confirmed with an external C++ mirror of the search.  The kernel itself cannot
run these searches (they need on the order of 10^9 elementary steps).  Never import this file
from `SortVsCheck.lean` or from `Sort22b.lean`.
-/

@[expose] public section

namespace SortVsCheck

theorem searchOK_seven_native : Sort22b.SearchOK 7 := by
  unfold Sort22b.SearchOK; native_decide

/-- native_decide-checked (not a kernel proof). -/
theorem twoKeyN_two_eight_native : TwoKeyN 2 8 :=
  twoKeyN_two_of_search (K := 7) (by norm_num) searchOK_seven_native

end SortVsCheck
