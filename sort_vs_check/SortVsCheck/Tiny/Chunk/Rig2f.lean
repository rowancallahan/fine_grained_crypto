module

public import SortVsCheck.Tiny.Chunk.Rig2f_f0
public import SortVsCheck.Tiny.Chunk.Rig2f_f1
public import SortVsCheck.Tiny.Chunk.Rig2f_f2
public import SortVsCheck.Tiny.Chunk.Rig2f_f3
public import SortVsCheck.Tiny.Chunk.Rig2f_f4

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem Rig2f : gsearchX (indepAdm 2 false) [Sort22c.rs 2 false 52800, Sort22c.rs 2 false 64908] (finM U9_20 FM9_20) 5 [] :=
  gsearchX_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 43520, 170, 21760, 65450, 21930, 52224, 204, 13056, 65484, 13260] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Rig2f_0, Rig2f_1, Rig2f_2, Rig2f_3, Rig2f_4, Rig2f_5, Rig2f_6, Rig2f_7, Rig2f_8, Rig2f_9, Rig2f_10, Rig2f_11, Rig2f_12, Rig2f_13, Rig2f_14])

end Sort22d
end SortVsCheck
