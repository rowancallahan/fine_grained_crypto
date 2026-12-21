module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_29_15 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [12336, 1028, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [12336, 1028, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [12336, 1028, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 4112, 47802, 39578, 44718, 49344, 64764, 15420, 52224, 13056, 65484, 13260, 51400, 32896, 19532, 60652, 27756, 12850, 65278, 13878, 61440, 65520, 62708, 12288, 52992, 48, 65328, 53040, 64256, 65284, 64260, 40960, 24320, 65440, 24480, 64000, 65530, 13364, 45232, 37008, 51914, 42148] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 4112, 47802, 39578, 44718, 13260, 32896, 19532, 60652, 27756, 12850, 65520, 65284, 40960, 24320, 65440, 24480, 65530, 45232, 37008, 42148]) (sm := [49344, 64764, 15420, 52224, 13056, 65484, 51400, 65278, 13878, 61440, 62708, 12288, 52992, 48, 65328, 53040, 64256, 64260, 64000, 13364, 51914]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_29_19 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [13056, 1028, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13056, 1028, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13056, 1028, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 44718, 49344, 64764, 15420, 52224, 65484, 13260, 51400, 32896, 19532, 60652, 27756, 65278, 13878, 61440, 65520, 12288, 49392, 768, 62448, 50160, 62708, 64256, 65284, 64260, 40960, 24320, 65440, 24480, 64000, 65530, 14084, 8192, 4864, 32928, 45984, 37792, 12800, 256, 51450, 64506, 51706, 42148] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 44718, 13260, 32896, 19532, 60652, 27756, 65520, 65284, 40960, 24320, 65440, 24480, 65530, 8192, 4864, 32928, 45984, 37792, 42148]) (sm := [49344, 64764, 15420, 52224, 65484, 51400, 65278, 13878, 61440, 12288, 49392, 768, 62448, 50160, 62708, 64256, 64260, 64000, 14084, 12800, 256, 51450, 64506, 51706]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_29_21 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [13260, 1028, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13260, 1028, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13260, 1028, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 44718, 49344, 64764, 15420, 52224, 65484, 51400, 32896, 19532, 60652, 27756, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62708, 64256, 65284, 64260, 40960, 24320, 65440, 24480, 64000, 65530, 13256, 14284, 14280, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 42148] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 44718, 49344, 64764, 15420, 52224, 65484, 51400, 32896, 19532, 60652, 27756, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62708, 64256, 65284, 64260, 40960, 24320, 65440, 24480, 64000, 65530, 13256, 14284, 14280, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 42148]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_29_25 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [8224, 1028, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [8224, 1028, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [8224, 1028, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 44718, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 60652, 51400, 32896, 19532, 27756, 12850, 65278, 13878, 61440, 65520, 53456, 62708, 8192, 57088, 32, 65312, 57120, 64256, 65284, 64260, 40960, 24320, 65440, 24480, 64000, 65530, 9252, 56026, 42148] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 44718, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 60652, 51400, 32896, 19532, 27756, 12850, 65278, 13878, 61440, 65520, 53456, 62708, 8192, 57088, 32, 65312, 57120, 64256, 65284, 64260, 40960, 24320, 65440, 24480, 64000, 65530, 9252, 56026, 42148]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_29 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [1028, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [1028, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [1028, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44718, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 51400, 32896, 19532, 8224, 60652, 27756, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62708, 1024, 64256, 4, 65284, 64260, 40960, 24320, 65440, 24480, 64000, 1280, 65530, 1530, 42148] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44718, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 51400, 32896, 19532, 8224, 60652, 27756, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62708, 1024, 64256, 4, 65284, 64260, 40960, 24320, 65440, 24480, 64000, 1280, 65530, 1530, 42148]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_29_15, (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_29_19, (by decide +kernel), MainS0_29_21, (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_29_25, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
