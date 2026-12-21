module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_25_19 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13260, 8224, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 8224, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 8224, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 35466, 49344, 64764, 15420, 52224, 65484, 60652, 32896, 19532, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 53456, 57088, 65312, 57120, 40960, 24320, 65440, 24480, 64000, 65530, 5068, 13292, 5100, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 56026] (by decide +kernel)
  (forall_split (big := [34952, 20560, 23130, 8840, 35466, 49344, 64764, 15420, 32896, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 53456, 64000, 65530, 8320, 13000, 260, 51250, 64510, 51510, 56026]) (sm := [17476, 61166, 26214, 43520, 21760, 65450, 21930, 34850, 4420, 48110, 39270, 52224, 65484, 60652, 19532, 27756, 57088, 65312, 57120, 40960, 24320, 65440, 24480, 5068, 13292, 5100, 4940, 32800, 46060, 37740]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_25 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [8224, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [8224, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [8224, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35466, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 60652, 32896, 19532, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53456, 8192, 57088, 32, 65312, 57120, 40960, 24320, 65440, 24480, 64000, 65530, 56026] (by decide +kernel)
  (forall_split (big := [34952, 8738, 20560, 23130, 35466, 49344, 12336, 64764, 15420, 13260, 32896, 51400, 12850, 65278, 13878, 61440, 65520, 53456, 65312, 57120, 64000, 65530, 56026]) (sm := [17476, 61166, 26214, 43520, 21760, 65450, 21930, 52224, 13056, 65484, 60652, 19532, 27756, 8192, 57088, 32, 40960, 24320, 65440, 24480]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_25_19, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_26 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [60652, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [60652, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [60652, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [61166, 65450, 43176, 514, 17990, 64764, 65484, 65278, 61440, 65520, 57568, 4112, 7196, 60416, 4864, 236, 65516, 5100, 65440, 64000, 65530, 59624, 4626, 5654] (by decide +kernel)
  (forall_split (big := [61166, 43176, 514, 64764, 65278, 61440, 65520, 57568, 4112, 7196, 64000, 65530, 59624, 4626, 5654]) (sm := [65450, 17990, 65484, 60416, 4864, 236, 65516, 5100, 65440]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
