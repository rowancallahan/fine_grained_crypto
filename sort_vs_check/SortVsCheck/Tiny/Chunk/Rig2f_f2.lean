module

public import SortVsCheck.Tiny.Sort22dSplit

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig2f_6 : gsearchX (indepAdm 2 false) [Sort22c.rs 2 false 52800, Sort22c.rs 2 false 64908] (finM U9_20 FM9_20) 4 [170] :=
  gsearchX_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 21760, 21930, 43520, 52224, 204, 13056, 65484, 13260, 136, 52292, 34, 52462, 52326, 65450] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig2f_7 : gsearchX (indepAdm 2 false) [Sort22c.rs 2 false 52800, Sort22c.rs 2 false 64908] (finM U9_20 FM9_20) 4 [21760] :=
  gsearchX_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 21930, 65450, 52224, 65484, 17408, 35020, 4352, 56780, 39372, 43520] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig2f_8 : gsearchX (indepAdm 2 false) [Sort22c.rs 2 false 52800, Sort22c.rs 2 false 64908] (finM U9_20 FM9_20) 4 [65450] := by decide +kernel


end Sort22d
end SortVsCheck
