module

public import SortVsCheck.TwoKeyTopPieces
public import SortVsCheck.SeedFree

/-! The residual Prop of the top step gives the seed-free single lemma `TwoKeyTopSixFrom1`,
hence three-key separation at every width. `TwoKeySixResidualOpen` is OPEN (hypothesis only). -/

@[expose] public section
namespace SortVsCheck

theorem twoKeyTopSixFrom1_of_residual (H : TwoKeySixResidualOpen) : TwoKeyTopSixFrom1 :=
  twoKeyTopSix_from1_of_residual H

theorem strictSeparation_three_of_sixResidual (H : TwoKeySixResidualOpen) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W :=
  strictSeparation_three_of_from1 (twoKeyTopSixFrom1_of_residual H) hW

end SortVsCheck

#print axioms SortVsCheck.twoKeyTopSixFrom1_of_residual
#print axioms SortVsCheck.strictSeparation_three_of_sixResidual
