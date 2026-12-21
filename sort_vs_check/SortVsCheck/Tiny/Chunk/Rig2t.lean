module

public import SortVsCheck.Tiny.Chunk.Rig2t_f0
public import SortVsCheck.Tiny.Chunk.Rig2t_f1
public import SortVsCheck.Tiny.Chunk.Rig2t_f2
public import SortVsCheck.Tiny.Chunk.Rig2t_f3
public import SortVsCheck.Tiny.Chunk.Rig2t_f4
public import SortVsCheck.Tiny.Chunk.Rig2t_f5

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig2t : gsearchX (indepAdm 2 true) [Sort22c.rs 2 true 52800, Sort22c.rs 2 true 64908] (finM U9_21 FM9_21) 5 [] :=
  gsearchX_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 43520, 170, 21760, 65450, 21930, 52224, 204, 13056, 65484, 13260] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Rig2t_0, Rig2t_1, Rig2t_2, Rig2t_3, Rig2t_4, Rig2t_5, Rig2t_6, Rig2t_7, Rig2t_8, Rig2t_9, Rig2t_10, Rig2t_11, Rig2t_12, Rig2t_13, Rig2t_14])

end Sort22d
end SortVsCheck
