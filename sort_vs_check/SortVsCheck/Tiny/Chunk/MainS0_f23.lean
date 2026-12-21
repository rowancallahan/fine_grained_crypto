module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_47_23 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [13260, 1530, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13260, 1530, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13260, 1530, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 45050, 44880, 49344, 64764, 15420, 52224, 65484, 51204, 52734, 51510, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62970, 62730, 64000, 65530, 40960, 24320, 65440, 24480, 456, 12804, 1074, 14334, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 42490, 42330] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 45050, 44880, 51204, 32896, 19532, 60652, 27756, 65520, 780, 62970, 62730, 65530, 40960, 24320, 65440, 24480, 12804, 8320, 4940, 32800, 46060, 37740, 260, 42490, 42330]) (sm := [49344, 64764, 15420, 52224, 65484, 52734, 51510, 51400, 65278, 13878, 61440, 12480, 49200, 62460, 49980, 64000, 456, 1074, 14334, 13000, 51250, 64510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_47 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [1530, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [1530, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [1530, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 1360, 45050, 44880, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 1224, 51204, 306, 52734, 51510, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 1290, 62970, 62730, 64000, 65530, 40960, 24320, 65440, 24480, 1370, 42490, 42330] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 1360, 45050, 44880, 3084, 15420, 13260, 51204, 51510, 32896, 19532, 8224, 60652, 27756, 13878, 65520, 4080, 62970, 62730, 65530, 40960, 24320, 65440, 24480, 1370, 42490, 42330]) (sm := [49344, 12336, 64764, 52224, 13056, 65484, 1224, 306, 52734, 51400, 12850, 65278, 61440, 3840, 1290, 64000]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_47_23, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
