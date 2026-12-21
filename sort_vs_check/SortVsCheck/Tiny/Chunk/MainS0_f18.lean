module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_40_23 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [13260, 160, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13260, 160, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13260, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 43530, 49344, 64764, 15420, 52224, 65484, 52300, 52460, 52332, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 61520, 65440, 40960, 24320, 24480, 64000, 65530, 13132, 13292, 13164, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 64090] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 43530, 51400, 65278, 13878, 61440, 12480, 61520, 40960, 64000, 65530, 8320, 13000, 260, 51250, 64510, 51510, 64090]) (sm := [49344, 64764, 15420, 52224, 65484, 52300, 52460, 52332, 32896, 19532, 60652, 27756, 65520, 49200, 780, 62460, 49980, 65440, 24320, 24480, 13132, 13292, 13164, 4940, 32800, 46060, 37740]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_40_35 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [1028, 160, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [1028, 160, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [1028, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44718, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 51400, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62708, 61520, 1024, 64256, 4, 65284, 64260, 65440, 40960, 24320, 24480, 64000, 1280, 65530, 1530, 1188, 42148, 64090] (by decide +kernel)
  (forall_split (big := [12336, 13056, 13260, 52460, 52332, 8224, 61440, 61520, 40960]) (sm := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44718, 43530, 49344, 3084, 64764, 15420, 52224, 65484, 51400, 52300, 32896, 19532, 60652, 27756, 12850, 65278, 13878, 3840, 65520, 4080, 62708, 1024, 64256, 4, 65284, 64260, 65440, 24320, 24480, 64000, 1280, 65530, 1530, 1188, 42148, 64090]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_40 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [160, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [160, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [160, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 170, 21760, 65450, 21930, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 128, 52300, 32, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 61520, 65440, 40960, 24320, 24480, 64000, 1280, 250, 65530, 1530, 64090] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 170, 21760, 65450, 21930, 43530, 12336, 13056, 13260, 52460, 52332, 8224, 51400, 1028, 12850, 65278, 13878, 61440, 240, 61520, 40960, 64000, 1280, 250, 65530, 1530, 64090]) (sm := [49344, 3084, 64764, 15420, 52224, 204, 65484, 128, 52300, 32, 32896, 19532, 60652, 27756, 3840, 65520, 4080, 65440, 24320, 24480]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_40_23, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_40_35, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
