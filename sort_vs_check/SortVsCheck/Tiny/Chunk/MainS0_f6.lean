module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_14_16 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [12336, 3084, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [12336, 3084, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [12336, 3084, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 4112, 47802, 39578, 41634, 44718, 42662, 49344, 64764, 15420, 52224, 13056, 65484, 13260, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 12288, 52992, 48, 65328, 53040, 62208, 65292, 62220, 40960, 24320, 65440, 24480, 64000, 65530, 45232, 37008, 51914, 44204, 62194, 63222] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 4112, 47802, 39578, 41634, 44718, 42662, 13260, 19532, 12850, 40960, 65530, 45232, 62194]) (sm := [49344, 64764, 15420, 52224, 13056, 65484, 32896, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12288, 52992, 48, 65328, 53040, 62208, 65292, 62220, 24320, 65440, 24480, 64000, 37008, 51914, 44204, 63222]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_14_22 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [13260, 3084, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13260, 3084, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13260, 3084, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 41634, 44718, 42662, 49344, 64764, 15420, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62208, 65292, 62220, 40960, 24320, 65440, 24480, 64000, 65530, 13248, 16332, 16320, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 44204, 62194, 63222] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 41634, 44718, 42662, 19532, 51400, 65278, 13878, 61440, 12480, 40960, 64000, 65530, 8320, 13000, 260, 51250, 64510, 51510, 62194, 63222]) (sm := [49344, 64764, 15420, 52224, 65484, 32896, 60652, 27756, 65520, 49200, 780, 62460, 49980, 62208, 65292, 62220, 24320, 65440, 24480, 13248, 16332, 16320, 4940, 32800, 46060, 37740, 44204]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_14_25 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [8224, 3084, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [8224, 3084, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [8224, 3084, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 41634, 44718, 42662, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 60652, 32896, 19532, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53456, 8192, 57088, 32, 65312, 57120, 62208, 65292, 62220, 40960, 24320, 65440, 24480, 64000, 65530, 11308, 56026, 44204, 62194, 63222] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 41634, 44718, 42662, 12336, 13260, 19532, 51400, 12850, 65278, 13878, 61440, 8192, 57088, 40960, 64000, 65530, 56026, 62194, 63222]) (sm := [49344, 64764, 15420, 52224, 13056, 65484, 60652, 32896, 27756, 65520, 53456, 32, 65312, 57120, 62208, 65292, 62220, 24320, 65440, 24480, 11308, 44204]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_14 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [3084, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [3084, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [3084, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2056, 41634, 44718, 42662, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 3072, 62208, 12, 65292, 62220, 40960, 24320, 65440, 24480, 64000, 65530, 44204, 62194, 63222] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2056, 41634, 44718, 42662, 12336, 13056, 13260, 19532, 8224, 51400, 12850, 65278, 13878, 61440, 40960, 64000, 65530, 62194, 63222]) (sm := [49344, 64764, 15420, 52224, 65484, 32896, 60652, 27756, 3840, 65520, 4080, 3072, 62208, 12, 65292, 62220, 24320, 65440, 24480, 44204]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_14_16, (by decide +kernel), MainS0_14_22, (by decide +kernel), MainS0_14_25, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
