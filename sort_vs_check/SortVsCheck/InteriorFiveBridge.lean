module

public import SortVsCheck.InteriorFiveSeed
public import SortVsCheck.LostSets

/-!
# `NonTopFive` gives the open `FiveNT` (LostSets) and `S2` (SixthSplit)
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

theorem fiveNT_of_nonTopFive (H : NonTopFive) : FiveNT := by
  intro w _ S hS j hj
  rcases H w S hS.1 hS.2 j hj with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

theorem s2_of_nonTopFive (H : NonTopFive) : S2 := by
  intro w S hS j hj
  have hj0 : j ≠ 0 := fun e => by simp [e, Interior] at hj
  rw [N_dual_embAt]
  exact H w S hS.1 hS.2 j hj0

end SortVsCheck

#print axioms SortVsCheck.fiveNT_of_nonTopFive
#print axioms SortVsCheck.s2_of_nonTopFive
