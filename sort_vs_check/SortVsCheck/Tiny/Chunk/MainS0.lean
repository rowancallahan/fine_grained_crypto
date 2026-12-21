module

public import SortVsCheck.Tiny.Chunk.MainS0_f0
public import SortVsCheck.Tiny.Chunk.MainS0_f1
public import SortVsCheck.Tiny.Chunk.MainS0_f2
public import SortVsCheck.Tiny.Chunk.MainS0_f3
public import SortVsCheck.Tiny.Chunk.MainS0_f4
public import SortVsCheck.Tiny.Chunk.MainS0_f5
public import SortVsCheck.Tiny.Chunk.MainS0_f6
public import SortVsCheck.Tiny.Chunk.MainS0_f7
public import SortVsCheck.Tiny.Chunk.MainS0_f8
public import SortVsCheck.Tiny.Chunk.MainS0_f9
public import SortVsCheck.Tiny.Chunk.MainS0_f10
public import SortVsCheck.Tiny.Chunk.MainS0_f11
public import SortVsCheck.Tiny.Chunk.MainS0_f12
public import SortVsCheck.Tiny.Chunk.MainS0_f13
public import SortVsCheck.Tiny.Chunk.MainS0_f14
public import SortVsCheck.Tiny.Chunk.MainS0_f15
public import SortVsCheck.Tiny.Chunk.MainS0_f16
public import SortVsCheck.Tiny.Chunk.MainS0_f17
public import SortVsCheck.Tiny.Chunk.MainS0_f18
public import SortVsCheck.Tiny.Chunk.MainS0_f19
public import SortVsCheck.Tiny.Chunk.MainS0_f20
public import SortVsCheck.Tiny.Chunk.MainS0_f21
public import SortVsCheck.Tiny.Chunk.MainS0_f22
public import SortVsCheck.Tiny.Chunk.MainS0_f23

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 6 [41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [41120, 64250]) :=
  gmS_split (k := 5) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 170, 21760, 65450, 21930, 49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 40960, 24320, 160, 65440, 24480, 64000, 1280, 250, 65530, 1530] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [MainS0_0, MainS0_1, MainS0_2, MainS0_3, MainS0_4, MainS0_5, MainS0_6, MainS0_7, MainS0_8, MainS0_9, MainS0_10, MainS0_11, MainS0_12, MainS0_13, MainS0_14, MainS0_15, MainS0_16, MainS0_17, MainS0_18, MainS0_19, MainS0_20, MainS0_21, MainS0_22, MainS0_23, MainS0_24, MainS0_25, MainS0_26, MainS0_27, MainS0_28, MainS0_29, MainS0_30, MainS0_31, MainS0_32, MainS0_33, MainS0_34, MainS0_35, MainS0_36, MainS0_37, MainS0_38, MainS0_39, MainS0_40, MainS0_41, MainS0_42, MainS0_43, MainS0_44, MainS0_45, MainS0_46, MainS0_47])

end Sort22d
end SortVsCheck
