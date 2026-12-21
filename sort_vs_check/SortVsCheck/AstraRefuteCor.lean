module

public import SortVsCheck.AstraRefute
public import SortVsCheck.PairReaders
public import SortVsCheck.InteriorSix

/-! Corollaries of `not_twoKeyPairTieCount`: the local statements `DegSix`, `SumSix` and
`InteriorSix` are false (they imply `TwoKeyPairTieCount`). -/

@[expose] public section
namespace SortVsCheck

theorem not_degSix : ¬ DegSix := CircTest.not_twoKeyPairTieCount

theorem not_sumSix : ¬ SumSix := fun h => not_degSix (sumSix_imp_degSix h)

theorem not_interiorSix : ¬ InteriorSix := fun h => not_degSix (degSix_of_interiorSix h)

end SortVsCheck

#print axioms SortVsCheck.not_sumSix
#print axioms SortVsCheck.not_interiorSix
