module

public import SortVsCheck.BlockTen
public import SortVsCheck.BlockTradeoffRefute

@[expose] public section

/-! `DeadFrontierRest` (equivalent to `TopBlock2`) is false. -/
namespace SortVsCheck

theorem not_deadFrontierRest : ¬ DeadFrontierRest :=
  fun h => CircTest.not_topBlock2 (topBlock2_iff_dfr.mpr h)

end SortVsCheck
