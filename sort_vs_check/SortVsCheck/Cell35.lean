module

public import SortVsCheck.AstraMuxStep
public import SortVsCheck.Cell32Fourteen

/-!
# Cell `(3, 5)`, conditional on the width-three two-top-zero residual

`MuxResidualLower 1 2` (OPEN in Lean; reduced by Astra's paper argument,
`data/astra/muxsearch/README.md`, to a five-input bound of `13` classes; SAT so far: sizes 10 and 11 UNSAT, 12 running,
`data/chain27/WIDTHS.md`) gives `SortFamBound 3 3 22`, hence `36` classes at width `5`,
above the checker's `35`.
-/

@[expose] public section

namespace SortVsCheck

/-- Conditional: the width-three residual bound gives `22` classes for three 3-bit keys. -/
theorem sortFamBound_three_three_22_of_mux (H : MuxResidualLower 1 2) : SortFamBound 3 3 22 :=
  widthStep_of_muxResidual H sortFamBound_three_two_fourteen
    (fun _ _ hF hS hW hsmall => peel_eight_of_L8 l8Theta hF hS hW hsmall)

/-- Conditional: `36` classes for three 5-bit keys. -/
theorem sortFamBound_three_five_36_of_mux (H : MuxResidualLower 1 2) : SortFamBound 3 5 36 :=
  sortFamBound_add widthStep_three_seven (w := 3) (by omega)
    (sortFamBound_three_three_22_of_mux H) 2

/-- **Conditional:** `StrictSeparation 3 5` from `MuxResidualLower 1 2`. -/
theorem strictSeparation_three_five_of_mux (H : MuxResidualLower 1 2) : StrictSeparation 3 5 :=
  strictSeparation_of_sortFamBound (by omega) (by omega) (sortFamBound_three_five_36_of_mux H)
    (by omega)

end SortVsCheck

#print axioms SortVsCheck.strictSeparation_three_five_of_mux
