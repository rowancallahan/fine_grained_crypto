module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_23_1 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [61166, 32896, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [61166, 32896, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [61166, 32896, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 64764, 65484, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 60928, 4352, 238, 65518, 4590, 65408, 65440, 64000, 65530, 28270, 20046, 60138, 5140] (by decide +kernel)
  (forall_split (big := [64764, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 65408, 64000, 65530, 60138, 5140]) (sm := [65450, 65484, 60928, 4352, 238, 65518, 4590, 65440, 28270, 20046]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_23_11 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [65278, 32896, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [65278, 32896, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [65278, 32896, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 21588, 65484, 65520, 3598, 65024, 256, 254, 65534, 510, 65408, 65440, 65530, 32382, 24158] (by decide +kernel)
  (forall_split (big := [65450, 21588, 65484, 65520, 3598, 65024, 256, 254, 65534, 510, 65408, 65440, 65530, 32382, 24158]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_23_17 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [128, 32896, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [128, 32896, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [128, 32896, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 170, 21760, 65450, 21930, 43562, 10794, 49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 52300, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 61552, 28784, 65408, 32768, 32512, 32640, 40960, 24320, 160, 65440, 24480, 64000, 1280, 250, 65530, 1530, 40992, 64122, 31354] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 65278, 1280]) (sm := [34952, 8738, 17476, 26214, 2570, 20560, 23130, 43520, 170, 65450, 21930, 43562, 10794, 49344, 3084, 12336, 64764, 15420, 52224, 204, 65484, 52300, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 13878, 61440, 240, 3840, 65520, 4080, 61552, 28784, 65408, 32768, 32512, 32640, 40960, 24320, 160, 65440, 24480, 64000, 250, 65530, 1530, 40992, 64122, 31354]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_23 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [32896, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [32896, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [32896, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 43520, 65450, 10794, 49344, 64764, 52224, 65484, 60652, 51400, 65278, 61440, 65520, 28784, 32768, 32512, 128, 65408, 32640, 40960, 65440, 64000, 65530, 31354] (by decide +kernel)
  (forall_split (big := [34952, 61166, 43520, 65450, 10794, 49344, 64764, 52224, 65484, 60652, 51400, 65278, 61440, 65520, 28784, 32768, 32512, 128, 65408, 32640, 40960, 65440, 64000, 65530, 31354]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), MainS2_23_1, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_23_11, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_23_17, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_24 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [19532, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [19532, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [19532, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2056, 41634, 59110, 49344, 64764, 52224, 65484, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 16448, 45232, 48316, 19456, 45824, 76, 65356, 45900, 40960, 24320, 65440, 24480, 64000, 65530, 18504, 45746, 46774] (by decide +kernel)
  (forall_split (big := [34952, 20560, 23130, 2056, 41634, 49344, 64764, 52224, 32896, 51400, 65278, 61440, 65520, 16448, 45232, 48316, 65356, 64000, 65530, 18504, 45746, 46774]) (sm := [61166, 26214, 43520, 21760, 65450, 21930, 59110, 65484, 60652, 27756, 19456, 45824, 76, 45900, 40960, 24320, 65440, 24480]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
