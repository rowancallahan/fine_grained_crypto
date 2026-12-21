module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_44_21 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [13260, 1280, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13260, 1280, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13260, 1280, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 44970, 49344, 64764, 15420, 52224, 65484, 51404, 52684, 51660, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62960, 64000, 40960, 24320, 65440, 24480, 65530, 13004, 14284, 14028, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 42400] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 44970, 32896, 19532, 60652, 27756, 65520, 780, 62960, 40960, 24320, 65440, 24480, 65530, 8320, 4940, 32800, 46060, 37740, 260, 42400]) (sm := [49344, 64764, 15420, 52224, 65484, 51404, 52684, 51660, 51400, 65278, 13878, 61440, 12480, 49200, 62460, 49980, 64000, 13004, 14284, 14028, 13000, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_44 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [1280, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [1280, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [1280, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44970, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 1024, 51404, 256, 52684, 51660, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62960, 64000, 40960, 24320, 65440, 24480, 65530, 1530, 42400] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44970, 3084, 13260, 51404, 51660, 32896, 19532, 8224, 60652, 27756, 3840, 65520, 62960, 40960, 24320, 65440, 24480, 65530, 42400]) (sm := [49344, 12336, 64764, 15420, 52224, 13056, 65484, 1024, 256, 52684, 51400, 12850, 65278, 13878, 61440, 4080, 64000, 1530]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_44_21, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_45_23 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [13260, 250, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13260, 250, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13260, 250, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 43770, 43600, 49344, 64764, 15420, 52224, 65484, 52228, 52478, 52278, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 61690, 61450, 65530, 40960, 24320, 65440, 24480, 64000, 13060, 13310, 13110, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 41210, 41050] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 43770, 43600, 65484, 52228, 32896, 19532, 60652, 27756, 65520, 780, 61690, 65530, 40960, 24320, 65440, 24480, 13060, 13110, 8320, 4940, 32800, 46060, 37740, 260, 41210, 41050]) (sm := [49344, 64764, 15420, 52224, 52478, 52278, 51400, 65278, 13878, 61440, 12480, 49200, 62460, 49980, 61450, 64000, 13310, 13000, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_45 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [250, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [250, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [250, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 80, 43770, 43600, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 200, 52228, 50, 52478, 52278, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 10, 61690, 61450, 65530, 40960, 24320, 65440, 24480, 64000, 1280, 1530, 90, 41210, 41050] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 80, 43770, 43600, 3084, 65484, 13260, 52228, 32896, 19532, 8224, 60652, 27756, 1028, 65520, 10, 61690, 65530, 40960, 24320, 65440, 24480, 90, 41210, 41050]) (sm := [49344, 12336, 64764, 15420, 52224, 13056, 200, 50, 52478, 52278, 51400, 12850, 65278, 13878, 61440, 3840, 4080, 61450, 64000, 1280, 1530]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_45_23, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_46 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [65530, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [65530, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [65530, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [21840, 52424, 4, 13106, 65534, 13110, 3850, 24410] (by decide +kernel)
  (forall_split (big := [21840, 52424, 4, 13106, 65534, 13110, 3850, 24410]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
