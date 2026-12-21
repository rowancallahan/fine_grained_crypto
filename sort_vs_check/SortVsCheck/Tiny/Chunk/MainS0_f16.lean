module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_34 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [240, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [240, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [240, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 43530, 80, 43770, 43610, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 192, 52236, 48, 52476, 52284, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 40960, 24320, 65440, 24480, 64000, 1280, 250, 65530, 1530, 41200, 41040, 64010] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 43530, 80, 43770, 43610, 13260, 8224, 1028, 40960, 250, 65530, 41200, 41040]) (sm := [49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 192, 52236, 48, 52476, 52284, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 24320, 65440, 24480, 64000, 1280, 1530, 64010]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_35_22 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [13260, 3840, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13260, 3840, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13260, 3840, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 41130, 44970, 42410, 49344, 64764, 15420, 52224, 65484, 49356, 53196, 50124, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 40960, 24320, 65440, 24480, 64000, 65530, 12492, 16332, 15564, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 44960, 61690, 62970] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 41130, 44970, 42410, 40960, 24320, 65530, 8320, 260, 61690, 62970]) (sm := [49344, 64764, 15420, 52224, 65484, 49356, 53196, 50124, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 65440, 24480, 64000, 12492, 16332, 15564, 4940, 32800, 46060, 37740, 13000, 51250, 64510, 51510, 44960]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_35 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [3840, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [3840, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [3840, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2560, 41130, 44970, 42410, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 3072, 49356, 768, 53196, 50124, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 4080, 40960, 24320, 65440, 24480, 64000, 65530, 44960, 61690, 62970] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2560, 41130, 44970, 42410, 13260, 8224, 40960, 24320, 65530, 61690, 62970]) (sm := [49344, 12336, 64764, 15420, 52224, 13056, 65484, 3072, 49356, 768, 53196, 50124, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 4080, 65440, 24480, 64000, 44960]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_35_22, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_36 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [65520, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [65520, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [65520, 41120, 64250]) := by decide +kernel


end Sort22d
end SortVsCheck
