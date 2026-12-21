module

public import SortVsCheck.Tiny.Sort22dSplit

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig0f_12 : gsearchX (indepAdm 0 false) [Sort22c.rs 0 false 52800, Sort22c.rs 0 false 64908] (finM U9_00 FM9_00) 4 [3840] :=
  gsearchX_split (k := 3) (by decide +kernel) [49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 3072, 49356, 768, 53196, 50124, 4080, 65520, 61440] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0f_13 : gsearchX (indepAdm 0 false) [Sort22c.rs 0 false 52800, Sort22c.rs 0 false 64908] (finM U9_00 FM9_00) 4 [65520] :=
  gsearchX_split (k := 3) (by decide +kernel) [52416, 12, 13104, 65532, 13116] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0f_14 : gsearchX (indepAdm 0 false) [Sort22c.rs 0 false 52800, Sort22c.rs 0 false 64908] (finM U9_00 FM9_00) 4 [4080] :=
  gsearchX_split (k := 3) (by decide +kernel) [49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 3264, 49164, 816, 53244, 49980, 61440, 65520] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])


end Sort22d
end SortVsCheck
