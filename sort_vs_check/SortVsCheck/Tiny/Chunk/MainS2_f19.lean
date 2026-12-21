module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_29_21 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13260, 1028, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 1028, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 1028, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 44718, 49344, 64764, 15420, 52224, 65484, 51400, 32896, 19532, 60652, 27756, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62708, 64256, 65284, 64260, 40960, 24320, 65440, 24480, 64000, 65530, 13256, 14284, 14280, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 42148] (by decide +kernel)
  (forall_split (big := [17476, 61166, 20560, 23130, 21760, 4420, 44718, 49344, 64764, 15420, 32896, 19532, 60652, 27756, 65278, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62708, 40960, 24320, 65440, 24480, 8320, 4940, 32800, 46060, 37740, 260, 42148]) (sm := [34952, 26214, 43520, 65450, 21930, 8840, 34850, 48110, 39270, 52224, 65484, 51400, 13878, 64256, 65284, 64260, 64000, 65530, 13256, 14284, 14280, 13000, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_29 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [1028, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [1028, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [1028, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44718, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 51400, 32896, 19532, 8224, 60652, 27756, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62708, 1024, 64256, 4, 65284, 64260, 40960, 24320, 65440, 24480, 64000, 1280, 65530, 1530, 42148] (by decide +kernel)
  (forall_split (big := [17476, 61166, 2570, 20560, 23130, 21760, 44718, 49344, 3084, 12336, 64764, 15420, 13056, 13260, 32896, 19532, 8224, 60652, 27756, 65278, 61440, 3840, 65520, 4080, 62708, 64256, 64260, 40960, 24320, 65440, 24480, 1280, 42148]) (sm := [34952, 8738, 26214, 43520, 65450, 21930, 52224, 65484, 51400, 12850, 13878, 1024, 4, 65284, 64000, 65530, 1530]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_29_21, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
