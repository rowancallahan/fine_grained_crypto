module

public import SortVsCheck.Tiny.Chunk.Rig0t_f0
public import SortVsCheck.Tiny.Chunk.Rig0t_f1
public import SortVsCheck.Tiny.Chunk.Rig0t_f2
public import SortVsCheck.Tiny.Chunk.Rig0t_f3
public import SortVsCheck.Tiny.Chunk.Rig0t_f4

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig0t : gsearchX (indepAdm 0 true) [Sort22c.rs 0 true 52800, Sort22c.rs 0 true 64908] (finM U9_01 FM9_01) 5 [] :=
  gsearchX_split (k := 4) (by decide +kernel) [49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 61440, 240, 3840, 65520, 4080] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Rig0t_0, Rig0t_1, Rig0t_2, Rig0t_3, Rig0t_4, Rig0t_5, Rig0t_6, Rig0t_7, Rig0t_8, Rig0t_9, Rig0t_10, Rig0t_11, Rig0t_12, Rig0t_13, Rig0t_14])

end Sort22d
end SortVsCheck
