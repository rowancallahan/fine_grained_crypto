module

public import SortVsCheck.Cell33Theta

/-!
# The cell `(4, 3)` in B2: what is proved, what remains

* `sortFamBound_four_three`: **proved**, `26` (the `(3, 3)` bound `20` plus one key, `2 * 3`).
  Checker: `29`. Separation needs `30`; shortfall `4`.
* Conditionals (OPEN hypotheses), each enough for `StrictSeparation 4 3`:
  - `of_keyStep`: adding the fourth 3-bit key costs `10` (proved: `6`);
  - `of_33`: three 3-bit keys need `24` (proved: `20`);
  - `of_42`: four 2-bit keys need `22` (proved: `17`), with the proved layer step `8`.
-/

@[expose] public section

namespace SortVsCheck

/-- **Proved:** four 3-bit keys need at least `26` classes. -/
theorem sortFamBound_four_three : SortFamBound 4 3 26 :=
  sortFamBound_succ (n := 3) (by omega) 3 20 sortFamBound_three_three

/-- Conditional (open): one more 3-bit key on top of three costs `10`. -/
theorem strictSeparation_four_three_of_keyStep
    (h : ∀ B, SortFamBound 3 3 B → SortFamBound 4 3 (B + 10)) : StrictSeparation 4 3 :=
  strictSeparation_of_sortFamBound (by omega) (by omega) (h 20 sortFamBound_three_three)
    (by omega)

/-- Conditional (open): `SortFamBound 3 3 24`. -/
theorem strictSeparation_four_three_of_33 (h : SortFamBound 3 3 24) : StrictSeparation 4 3 :=
  strictSeparation_of_sortFamBound (by omega) (by omega)
    (sortFamBound_succ (n := 3) (by omega) 3 24 h) (by omega)

/-- Conditional (open): `SortFamBound 4 2 22`, through the proved layer step `2 * 4`. -/
theorem strictSeparation_four_three_of_42 (h : SortFamBound 4 2 22) : StrictSeparation 4 3 :=
  strictSeparation_of_sortFamBound (by omega) (by omega)
    (widthStep_layer (n := 4) (by omega) 2 22 (by omega) h) (by omega)

end SortVsCheck

#print axioms SortVsCheck.sortFamBound_four_three
#print axioms SortVsCheck.strictSeparation_four_three_of_keyStep
