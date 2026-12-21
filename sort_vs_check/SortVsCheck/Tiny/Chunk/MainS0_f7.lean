module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_15_20 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [13260, 12336, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13260, 12336, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13260, 12336, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 35466, 47802, 39578, 49344, 64764, 15420, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 52992, 65328, 53040, 40960, 24320, 65440, 24480, 64000, 65530, 972, 13308, 1020, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 45232, 37008, 51914] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 35466, 47802, 39578, 32896, 19532, 60652, 27756, 65520, 780, 40960, 24320, 65440, 24480, 65530, 8320, 4940, 32800, 46060, 37740, 260, 45232, 37008]) (sm := [49344, 64764, 15420, 52224, 65484, 51400, 65278, 13878, 61440, 12480, 49200, 62460, 49980, 52992, 65328, 53040, 64000, 972, 13308, 1020, 13000, 51250, 64510, 51510, 51914]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_15 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [12336, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [12336, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [12336, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 4112, 47802, 39578, 49344, 64764, 15420, 52224, 13056, 65484, 13260, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 12288, 52992, 48, 65328, 53040, 40960, 24320, 65440, 24480, 64000, 65530, 45232, 37008, 51914] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 4112, 47802, 39578, 13260, 32896, 19532, 60652, 27756, 12850, 65520, 40960, 24320, 65440, 24480, 65530, 45232, 37008]) (sm := [49344, 64764, 15420, 52224, 13056, 65484, 51400, 65278, 13878, 61440, 12288, 52992, 48, 65328, 53040, 64000, 51914]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_15_20, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_16 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [64764, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [64764, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [64764, 41120, 64250]) := by decide +kernel

theorem MainS0_17 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [15420, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [15420, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [15420, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 10280, 33410, 5140, 48830, 38550, 49344, 64764, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 61440, 65520, 15360, 49920, 60, 65340, 49980, 40960, 24320, 65440, 24480, 64000, 65530, 7196, 48316, 40092, 14392, 49858, 50886] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 10280, 33410, 5140, 48830, 38550, 27756, 49980, 40960, 24480, 65530, 40092, 50886]) (sm := [49344, 64764, 52224, 65484, 32896, 19532, 60652, 51400, 65278, 61440, 65520, 15360, 49920, 60, 65340, 24320, 65440, 64000, 7196, 48316, 14392, 49858]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_18 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [52224, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [52224, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [52224, 41120, 64250]) := by decide +kernel


end Sort22d
end SortVsCheck
