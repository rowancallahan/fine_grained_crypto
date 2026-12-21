module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_19_28 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [8224, 204, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [8224, 204, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [8224, 204, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 43554, 43758, 43622, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 60652, 32896, 19532, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53456, 61488, 61692, 61500, 8192, 57088, 32, 65312, 57120, 40960, 24320, 65440, 24480, 64000, 65530, 8428, 56026, 40992, 41196, 41068, 64050, 64254, 64054] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 43554, 43758, 43622, 12336, 13260, 51400, 12850, 65278, 13878, 61440, 8192, 57088, 40960, 64000, 65530, 56026, 64050, 64254, 64054]) (sm := [49344, 64764, 15420, 52224, 13056, 65484, 60652, 32896, 19532, 27756, 65520, 53456, 61488, 61692, 61500, 32, 65312, 57120, 24320, 65440, 24480, 8428, 40992, 41196, 41068]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_19 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [204, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [204, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [204, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 136, 43554, 68, 43758, 43622, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 192, 61488, 12, 61692, 61500, 40960, 24320, 65440, 24480, 64000, 1280, 250, 65530, 1530, 128, 76, 40992, 41196, 41068, 200, 4, 64050, 64254, 64054] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 136, 43554, 68, 43758, 43622, 12336, 13056, 13260, 8224, 51400, 1028, 12850, 65278, 13878, 61440, 40960, 64000, 1280, 250, 65530, 1530, 200, 4, 64050, 64254, 64054]) (sm := [49344, 3084, 64764, 15420, 52224, 65484, 32896, 19532, 60652, 27756, 240, 3840, 65520, 4080, 192, 61488, 12, 61692, 61500, 24320, 65440, 24480, 128, 76, 40992, 41196, 41068]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_19_28, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
