module

public import SortVsCheck.Tiny.Sort22dSplit

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig0t_5 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 4 [52224] :=
  gsearchX_split (k := 3) (by decide +kernel) [64764, 65484, 61440, 65520, 49152, 12528, 3072, 64752, 15600] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0t_6 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 4 [204] :=
  gsearchX_split (k := 3) (by decide +kernel) [49344, 3084, 12336, 64764, 15420, 13056, 13260, 52224, 61440, 240, 3840, 65520, 4080, 192, 61488, 12, 61692, 61500, 65484] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0t_7 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 4 [13056] :=
  gsearchX_split (k := 3) (by decide +kernel) [49344, 64764, 15420, 13260, 65484, 61440, 65520, 12288, 49392, 768, 62448, 50160, 52224] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])

theorem Rig0t_8 : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 4 [65484] := by decide +kernel


end Sort22d
end SortVsCheck
