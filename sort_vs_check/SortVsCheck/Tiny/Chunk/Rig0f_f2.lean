module

public import SortVsCheck.Tiny.Sort22dSplit

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig0f_6 : gsearchX (indepAdm 0 false) [Sort22c.rs 0 false 52800, Sort22c.rs 0 false 64908] (finM U9_00 FM9_00) 4 [204] :=
  gsearchX_split (k := 3) (by decide +kernel) [49344, 3084, 12336, 64764, 15420, 13056, 13260, 52224, 61440, 240, 3840, 65520, 4080, 192, 61488, 12, 61692, 61500, 65484] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0f_7 : gsearchX (indepAdm 0 false) [Sort22c.rs 0 false 52800, Sort22c.rs 0 false 64908] (finM U9_00 FM9_00) 4 [13056] :=
  gsearchX_split (k := 3) (by decide +kernel) [49344, 64764, 15420, 13260, 65484, 61440, 65520, 12288, 49392, 768, 62448, 50160, 52224] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0f_8 : gsearchX (indepAdm 0 false) [Sort22c.rs 0 false 52800, Sort22c.rs 0 false 64908] (finM U9_00 FM9_00) 4 [65484] := by decide +kernel


end Sort22d
end SortVsCheck
