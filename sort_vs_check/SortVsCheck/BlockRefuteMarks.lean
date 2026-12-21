module

public import SortVsCheck.HiddenRefute

/-!
# Refuted block statements from BlockSplitGen / TopBlock3Seq (marks)

The fixed splits imply the refuted `SplitD` forms (`not_topBlock2SplitD`, `not_topBlock3SplitD`,
HiddenRefute.lean), hence are false.
-/

@[expose] public section
namespace SortVsCheck

theorem not_typed15Front3 : ¬ Typed15Front3 := fun H =>
  CircTest.Hid.not_topBlock3SplitD (splitD3_of_typed15Front3 H)

theorem not_typed10Front2 : ¬ Typed10Front2 := fun H =>
  CircTest.Hid.not_topBlock2SplitD (splitD2_of_typed10Front2 H)

end SortVsCheck

#print axioms SortVsCheck.not_typed15Front3
#print axioms SortVsCheck.not_typed10Front2
