module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_47_23 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13260, 1530, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 1530, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 1530, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 45050, 44880, 49344, 64764, 15420, 52224, 65484, 51204, 52734, 51510, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62970, 62730, 64000, 65530, 40960, 24320, 65440, 24480, 456, 12804, 1074, 14334, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 42490, 42330] (by decide +kernel)
  (forall_split (big := [61166, 20560, 23130, 21760, 21930, 4420, 44880, 49344, 64764, 15420, 32896, 19532, 60652, 27756, 65278, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62970, 62730, 40960, 24320, 65440, 24480, 456, 8320, 4940, 32800, 46060, 37740, 260, 42490, 42330]) (sm := [34952, 17476, 26214, 43520, 65450, 8840, 34850, 48110, 39270, 45050, 52224, 65484, 51204, 52734, 51510, 51400, 13878, 64000, 65530, 12804, 1074, 14334, 13000, 51250, 64510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_47_26 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [306, 1530, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [306, 1530, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [306, 1530, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 34, 43656, 272, 43962, 43928, 1360, 45050, 44880, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 52734, 1224, 51204, 51510, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 48, 61632, 258, 61938, 61890, 1290, 62970, 62730, 256, 65024, 50, 65330, 65074, 1280, 64000, 65530, 40960, 24320, 65440, 24480, 32, 274, 41088, 41394, 41362, 64200, 64506, 64456, 1370, 42490, 42330] (by decide +kernel)
  (forall_split (big := [1360, 13260, 32896, 65440, 41088, 1370]) (sm := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 34, 43656, 272, 43962, 43928, 45050, 44880, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 52734, 1224, 51204, 51510, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 48, 61632, 258, 61938, 61890, 1290, 62970, 62730, 256, 65024, 50, 65330, 65074, 1280, 64000, 65530, 40960, 24320, 24480, 32, 274, 41394, 41362, 64200, 64506, 64456, 42490, 42330]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_47_28 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [51510, 1530, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [51510, 1530, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [51510, 1530, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 34850, 8840, 16660, 60350, 25500, 64764, 52224, 65484, 52734, 60652, 65278, 61440, 65520, 49200, 12480, 2310, 63990, 14790, 62970, 62730, 51456, 13824, 54, 65334, 64000, 65530, 65440, 32800, 18710, 8320, 59830, 27030, 51250, 260, 13000, 64510] (by decide +kernel)
  (forall_split (big := [16660, 64764, 60652, 61440, 65520, 49200, 12480, 2310, 63990, 14790, 62970, 62730, 65440, 32800, 18710, 8320, 59830, 27030, 260]) (sm := [61166, 65450, 34850, 8840, 60350, 25500, 52224, 65484, 52734, 65278, 51456, 13824, 54, 65334, 64000, 65530, 51250, 13000, 64510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_47 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [1530, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [1530, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [1530, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 1360, 45050, 44880, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 1224, 51204, 306, 52734, 51510, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 1290, 62970, 62730, 64000, 65530, 40960, 24320, 65440, 24480, 1370, 42490, 42330] (by decide +kernel)
  (forall_split (big := [61166, 26214, 2570, 20560, 23130, 21760, 21930, 1360, 44880, 49344, 3084, 12336, 64764, 15420, 13056, 13260, 306, 51510, 32896, 19532, 8224, 60652, 27756, 65278, 13878, 61440, 3840, 65520, 4080, 1290, 62970, 62730, 40960, 24320, 65440, 24480, 1370, 42490, 42330]) (sm := [34952, 8738, 17476, 43520, 65450, 45050, 52224, 65484, 1224, 51204, 52734, 51400, 12850, 64000, 65530]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_47_23, MainS2_47_26, MainS2_47_28, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
