module

public import SortVsCheck.Tiny.Sort22dSplit

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig2f_3 : gsearchX (indepAdm 2 false) [Sort22c.rs 2 false 52800, Sort22c.rs 2 false 64908] (finM U9_20 FM9_20) 4 [61166] :=
  gsearchX_split (k := 3) (by decide +kernel) [65450, 65484, 60928, 4352, 238, 65518, 4590] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig2f_4 : gsearchX (indepAdm 2 false) [Sort22c.rs 2 false 52800, Sort22c.rs 2 false 64908] (finM U9_20 FM9_20) 4 [26214] :=
  gsearchX_split (k := 3) (by decide +kernel) [43520, 65450, 52224, 65484, 34952, 61166, 26112, 39168, 102, 65382, 39270] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig2f_5 : gsearchX (indepAdm 2 false) [Sort22c.rs 2 false 52800, Sort22c.rs 2 false 64908] (finM U9_20 FM9_20) 4 [43520] :=
  gsearchX_split (k := 3) (by decide +kernel) [61166, 65450, 52224, 65484, 34816, 17612, 8704, 61132, 26316] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])


end Sort22d
end SortVsCheck
