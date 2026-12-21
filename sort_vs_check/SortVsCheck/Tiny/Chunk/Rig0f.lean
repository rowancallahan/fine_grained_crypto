module

public import SortVsCheck.Tiny.Chunk.Rig0f_f0
public import SortVsCheck.Tiny.Chunk.Rig0f_f1
public import SortVsCheck.Tiny.Chunk.Rig0f_f2
public import SortVsCheck.Tiny.Chunk.Rig0f_f3
public import SortVsCheck.Tiny.Chunk.Rig0f_f4

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig0f : gsearchX (indepAdm 0 false) [Sort22c.rs 0 false 52800, Sort22c.rs 0 false 64908] (finM U9_00 FM9_00) 5 [] :=
  gsearchX_split (k := 4) (by decide +kernel) [49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 61440, 240, 3840, 65520, 4080] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Rig0f_0, Rig0f_1, Rig0f_2, Rig0f_3, Rig0f_4, Rig0f_5, Rig0f_6, Rig0f_7, Rig0f_8, Rig0f_9, Rig0f_10, Rig0f_11, Rig0f_12, Rig0f_13, Rig0f_14])

end Sort22d
end SortVsCheck
