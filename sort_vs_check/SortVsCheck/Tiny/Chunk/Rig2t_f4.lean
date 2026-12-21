module

public import SortVsCheck.Tiny.Sort22dSplit

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig2t_11 : gsearchX (indepAdm 2 true) [Sort22c.rs 2 true 52800, Sort22c.rs 2 true 64908] (finM U9_21 FM9_21) 4 [204] :=
  gsearchX_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 136, 43554, 68, 43758, 43622, 13056, 13260, 52224, 65484] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig2t_12 : gsearchX (indepAdm 2 true) [Sort22c.rs 2 true 52800, Sort22c.rs 2 true 64908] (finM U9_21 FM9_21) 4 [13056] :=
  gsearchX_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 13260, 65484, 52224] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig2t_13 : gsearchX (indepAdm 2 true) [Sort22c.rs 2 true 52800, Sort22c.rs 2 true 64908] (finM U9_21 FM9_21) 4 [65484] := by decide +kernel


end Sort22d
end SortVsCheck
