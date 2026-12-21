module

public import SortVsCheck.Tiny.Sort22dSplit

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig2t_0 : gsearchX (indepAdm 2 true) [Sort22c.rs 2 true 52800, Sort22c.rs 2 true 64908] (finM U9_21 FM9_21) 4 [34952] :=
  gsearchX_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 52224, 65484, 34816, 30464, 136, 65416, 30600] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig2t_1 : gsearchX (indepAdm 2 true) [Sort22c.rs 2 true 52800, Sort22c.rs 2 true 64908] (finM U9_21 FM9_21) 4 [8738] :=
  gsearchX_split (k := 3) (by decide +kernel) [17476, 26214, 43520, 21760, 65450, 21930, 34952, 52224, 13056, 65484, 13260, 61166, 8704, 56576, 34, 65314, 56610] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig2t_2 : gsearchX (indepAdm 2 true) [Sort22c.rs 2 true 52800, Sort22c.rs 2 true 64908] (finM U9_21 FM9_21) 4 [17476] :=
  gsearchX_split (k := 3) (by decide +kernel) [26214, 43520, 21760, 65450, 21930, 61166, 52224, 65484, 34952, 17408, 47872, 68, 65348, 47940] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])


end Sort22d
end SortVsCheck
