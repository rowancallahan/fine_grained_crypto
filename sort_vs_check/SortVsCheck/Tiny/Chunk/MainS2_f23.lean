module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_33_1 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [2730, 61440, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [2730, 61440, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [2730, 61440, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 40960, 20480, 64170, 23210, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 2184, 50244, 546, 52974, 50790, 49152, 3276, 12288, 64716, 15564, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 3840, 65520, 4080, 61520, 64090, 2560, 62720, 62890, 24320, 65440, 24480, 64000, 65530, 43530, 61600, 20640, 2810] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 52974, 65278, 62720]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 40960, 20480, 64170, 23210, 49344, 3084, 12336, 64764, 15420, 52224, 65484, 2184, 50244, 546, 50790, 49152, 3276, 12288, 64716, 15564, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 3840, 65520, 4080, 61520, 64090, 2560, 62890, 24320, 65440, 24480, 64000, 65530, 43530, 61600, 20640, 2810]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_33 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [61440, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [61440, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [61440, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [65450, 2730, 20480, 64170, 23210, 64764, 65484, 49152, 3276, 12288, 64716, 15564, 65278, 65520, 65440, 64000, 65530, 61600, 20640, 2810] (by decide +kernel)
  (forall_split (big := [65450, 2730, 20480, 64170, 23210, 64764, 65484, 49152, 3276, 12288, 64716, 15564, 65278, 65520, 65440, 64000, 65530, 61600, 20640, 2810]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), MainS2_33_1, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
