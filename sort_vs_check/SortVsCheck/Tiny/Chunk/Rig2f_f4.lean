module

public import SortVsCheck.Tiny.Sort22dSplit

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig2f_12 : gsearchX (indepAdm 2 false) [Sort22c.rs 2 false 52800, Sort22c.rs 2 false 64908] (finM U9_20 FM9_20) 4 [13056] :=
  gsearchX_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 13260, 65484, 52224] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig2f_13 : gsearchX (indepAdm 2 false) [Sort22c.rs 2 false 52800, Sort22c.rs 2 false 64908] (finM U9_20 FM9_20) 4 [65484] := by decide +kernel

theorem Rig2f_14 : gsearchX (indepAdm 2 false) [Sort22c.rs 2 false 52800, Sort22c.rs 2 false 64908] (finM U9_20 FM9_20) 4 [13260] :=
  gsearchX_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 52224, 65484] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])


end Sort22d
end SortVsCheck
