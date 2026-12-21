module

public import SortVsCheck.Tiny.Sort22dSplit

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig0f_2 : gsearchX (indepAdm 0 false) [Sort22c.rs 0 false 52800, Sort22c.rs 0 false 64908] (finM U9_00 FM9_00) 4 [12336] :=
  gsearchX_split (k := 3) (by decide +kernel) [15420, 52224, 13056, 65484, 13260, 64764, 61440, 65520, 49344, 12288, 52992, 48, 65328, 53040] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0f_3 : gsearchX (indepAdm 0 false) [Sort22c.rs 0 false 52800, Sort22c.rs 0 false 64908] (finM U9_00 FM9_00) 4 [64764] := by decide +kernel

theorem Rig0f_4 : gsearchX (indepAdm 0 false) [Sort22c.rs 0 false 52800, Sort22c.rs 0 false 64908] (finM U9_00 FM9_00) 4 [15420] :=
  gsearchX_split (k := 3) (by decide +kernel) [52224, 65484, 61440, 65520, 49344, 64764, 15360, 49920, 60, 65340, 49980] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0f_5 : gsearchX (indepAdm 0 false) [Sort22c.rs 0 false 52800, Sort22c.rs 0 false 64908] (finM U9_00 FM9_00) 4 [52224] :=
  gsearchX_split (k := 3) (by decide +kernel) [64764, 65484, 61440, 65520, 49152, 12528, 3072, 64752, 15600] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])


end Sort22d
end SortVsCheck
