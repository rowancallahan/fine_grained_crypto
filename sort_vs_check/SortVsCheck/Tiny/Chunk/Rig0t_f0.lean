module

public import SortVsCheck.Tiny.Sort22dSplit

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig0t_0 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 4 [49344] :=
  gsearchX_split (k := 3) (by decide +kernel) [64764, 52224, 65484, 61440, 65520, 49152, 16128, 192, 65472, 16320] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0t_1 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 4 [3084] :=
  gsearchX_split (k := 3) (by decide +kernel) [12336, 15420, 52224, 13056, 65484, 13260, 49344, 61440, 3840, 65520, 4080, 64764, 3072, 62208, 12, 65292, 62220] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])


end Sort22d
end SortVsCheck
