module

public import SortVsCheck.Tiny.Chunk.MainS2_f0
public import SortVsCheck.Tiny.Chunk.MainS2_f1
public import SortVsCheck.Tiny.Chunk.MainS2_f2
public import SortVsCheck.Tiny.Chunk.MainS2_f3
public import SortVsCheck.Tiny.Chunk.MainS2_f4
public import SortVsCheck.Tiny.Chunk.MainS2_f5
public import SortVsCheck.Tiny.Chunk.MainS2_f6
public import SortVsCheck.Tiny.Chunk.MainS2_f7
public import SortVsCheck.Tiny.Chunk.MainS2_f8
public import SortVsCheck.Tiny.Chunk.MainS2_f9
public import SortVsCheck.Tiny.Chunk.MainS2_f10
public import SortVsCheck.Tiny.Chunk.MainS2_f11
public import SortVsCheck.Tiny.Chunk.MainS2_f12
public import SortVsCheck.Tiny.Chunk.MainS2_f13
public import SortVsCheck.Tiny.Chunk.MainS2_f14
public import SortVsCheck.Tiny.Chunk.MainS2_f15
public import SortVsCheck.Tiny.Chunk.MainS2_f16
public import SortVsCheck.Tiny.Chunk.MainS2_f17
public import SortVsCheck.Tiny.Chunk.MainS2_f18
public import SortVsCheck.Tiny.Chunk.MainS2_f19
public import SortVsCheck.Tiny.Chunk.MainS2_f20
public import SortVsCheck.Tiny.Chunk.MainS2_f21
public import SortVsCheck.Tiny.Chunk.MainS2_f22
public import SortVsCheck.Tiny.Chunk.MainS2_f23
public import SortVsCheck.Tiny.Chunk.MainS2_f24
public import SortVsCheck.Tiny.Chunk.MainS2_f25
public import SortVsCheck.Tiny.Chunk.MainS2_f26
public import SortVsCheck.Tiny.Chunk.MainS2_f27
public import SortVsCheck.Tiny.Chunk.MainS2_f28
public import SortVsCheck.Tiny.Chunk.MainS2_f29
public import SortVsCheck.Tiny.Chunk.MainS2_f30
public import SortVsCheck.Tiny.Chunk.MainS2_f31
public import SortVsCheck.Tiny.Chunk.MainS2_f32
public import SortVsCheck.Tiny.Chunk.MainS2_f33
public import SortVsCheck.Tiny.Chunk.MainS2_f34

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 6 [41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [41120, 64250]) :=
  gmS_split (k := 5) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 170, 21760, 65450, 21930, 49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 40960, 24320, 160, 65440, 24480, 64000, 1280, 250, 65530, 1530] (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [MainS2_0, MainS2_1, MainS2_2, MainS2_3, MainS2_4, MainS2_5, MainS2_6, MainS2_7, MainS2_8, MainS2_9, MainS2_10, MainS2_11, MainS2_12, MainS2_13, MainS2_14, MainS2_15, MainS2_16, MainS2_17, MainS2_18, MainS2_19, MainS2_20, MainS2_21, MainS2_22, MainS2_23, MainS2_24, MainS2_25, MainS2_26, MainS2_27, MainS2_28, MainS2_29, MainS2_30, MainS2_31, MainS2_32, MainS2_33, MainS2_34, MainS2_35, MainS2_36, MainS2_37, MainS2_38, MainS2_39, MainS2_40, MainS2_41, MainS2_42, MainS2_43, MainS2_44, MainS2_45, MainS2_46, MainS2_47])

end Sort22d
end SortVsCheck
