module

public import SortVsCheck.Tiny.Sort22dSplit

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig0t_9 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 4 [13260] :=
  gsearchX_split (k := 3) (by decide +kernel) [49344, 64764, 15420, 61440, 65520, 12480, 49200, 780, 62460, 49980, 52224, 65484] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0t_10 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 4 [61440] :=
  gsearchX_split (k := 3) (by decide +kernel) [64764, 65484, 49152, 3276, 12288, 64716, 15564, 65520] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0t_11 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 4 [240] :=
  gsearchX_split (k := 3) (by decide +kernel) [49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 192, 52236, 48, 52476, 52284, 3840, 4080, 61440, 65520] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])


end Sort22d
end SortVsCheck
