module

public import SortVsCheck.Tiny.Sort22dSplit

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig0t_2_10 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 3 [52992, 12336] :=
  gsearchX_split (k := 2) (by decide +kernel) [65484, 768, 53196, 972, 64764, 61440, 49152, 12528, 65520, 16368, 53040, 65328] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0t_2 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 4 [12336] :=
  gsearchX_split (k := 3) (by decide +kernel) [15420, 52224, 13056, 65484, 13260, 64764, 61440, 65520, 49344, 12288, 52992, 48, 65328, 53040] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), Rig0t_2_10, (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0t_3 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 4 [64764] := by decide +kernel

theorem Rig0t_4 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 4 [15420] :=
  gsearchX_split (k := 3) (by decide +kernel) [52224, 65484, 61440, 65520, 49344, 64764, 15360, 49920, 60, 65340, 49980] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])


end Sort22d
end SortVsCheck
