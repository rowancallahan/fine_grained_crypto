module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_0_0 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [61166, 34952, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [61166, 34952, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [61166, 34952, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 64764, 65484, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 63736, 60928, 4352, 238, 65518, 4590, 65416, 65440, 64000, 65530, 20046, 60138, 5140] (by decide +kernel)
  (forall_split (big := [64764, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 63736, 60138]) (sm := [65450, 65484, 60928, 4352, 238, 65518, 4590, 65416, 65440, 64000, 65530, 20046, 5140]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_0 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [34952, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [34952, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [34952, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [61166, 43520, 65450, 49344, 64764, 52224, 65484, 60652, 51400, 65278, 61440, 65520, 28784, 2056, 63736, 30840, 34816, 30464, 136, 65416, 30600, 40960, 65440, 64000, 65530, 43176, 10280, 29298] (by decide +kernel)
  (forall_split (big := [61166, 49344, 64764, 60652, 51400, 65278, 61440, 65520, 28784, 2056, 63736, 30840, 40960, 65440, 43176, 10280]) (sm := [43520, 65450, 52224, 65484, 34816, 30464, 136, 65416, 30600, 64000, 65530, 29298]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [MainS2_0_0, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_1_17 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13260, 8738, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 8738, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 8738, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 49344, 64764, 15420, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 53456, 62194, 53970, 56576, 65314, 56610, 40960, 24320, 65440, 24480, 64000, 65530, 4556, 13294, 4590, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 41634, 33410, 55512] (by decide +kernel)
  (forall_split (big := [20560, 23130, 49344, 64764, 15420, 32896, 65278, 61440, 65520, 12480, 49200, 780, 62460, 49980, 53456, 62194, 53970, 8320, 260, 41634, 33410]) (sm := [34952, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 52224, 65484, 19532, 60652, 27756, 51400, 13878, 56576, 65314, 56610, 40960, 24320, 65440, 24480, 64000, 65530, 4556, 13294, 4590, 4940, 32800, 46060, 37740, 13000, 51250, 64510, 51510, 55512]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_1 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [8738, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [8738, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [8738, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53456, 514, 62194, 53970, 8704, 56576, 34, 65314, 56610, 40960, 24320, 65440, 24480, 64000, 65530, 41634, 33410, 55512] (by decide +kernel)
  (forall_split (big := [20560, 23130, 49344, 12336, 64764, 15420, 13260, 32896, 12850, 65278, 61440, 65520, 53456, 514, 62194, 53970, 41634, 33410]) (sm := [34952, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 52224, 13056, 65484, 19532, 60652, 27756, 51400, 13878, 8704, 56576, 34, 65314, 56610, 40960, 24320, 65440, 24480, 64000, 65530, 55512]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_1_17, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_2 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [17476, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [17476, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [17476, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 49344, 64764, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 61440, 65520, 16448, 45232, 62708, 46260, 17408, 47872, 68, 65348, 47940, 40960, 24320, 65440, 24480, 64000, 65530, 58596, 47802, 48830] (by decide +kernel)
  (forall_split (big := [20560, 23130, 49344, 64764, 32896, 19532, 65278, 61440, 65520, 16448, 45232, 62708, 46260, 47802, 48830]) (sm := [34952, 61166, 26214, 43520, 21760, 65450, 21930, 52224, 65484, 60652, 27756, 51400, 17408, 47872, 68, 65348, 47940, 40960, 24320, 65440, 24480, 64000, 65530, 58596]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
