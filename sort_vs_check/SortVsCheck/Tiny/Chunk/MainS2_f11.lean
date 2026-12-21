module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_17_11 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [33410, 15420, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [33410, 15420, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [33410, 15420, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 43520, 65450, 48830, 38550, 49344, 64764, 52224, 65484, 514, 52942, 20046, 60652, 51400, 65278, 61440, 65520, 28784, 62194, 29298, 33280, 32000, 130, 65410, 32130, 49920, 65340, 49980, 40960, 65440, 64000, 65530, 41634, 30840, 48316, 40092, 49858, 50886] (by decide +kernel)
  (forall_split (big := [61166, 48830, 65484, 52942, 20046, 65278, 32000, 49920, 65340, 49980]) (sm := [34952, 43520, 65450, 38550, 49344, 64764, 52224, 514, 60652, 51400, 61440, 65520, 28784, 62194, 29298, 33280, 130, 65410, 32130, 40960, 65440, 64000, 65530, 41634, 30840, 48316, 40092, 49858, 50886]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_17_13 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [48830, 15420, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [48830, 15420, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [48830, 15420, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 49344, 64764, 52224, 65484, 35980, 16448, 65278, 29298, 60652, 51400, 61440, 65520, 45232, 3598, 20046, 48640, 16640, 190, 65470, 16830, 49920, 65340, 49980, 65440, 64000, 65530, 7710, 47802, 49858, 50886] (by decide +kernel)
  (forall_split (big := [52224, 35980, 29298, 190, 49920, 65340, 49980]) (sm := [61166, 65450, 49344, 64764, 65484, 16448, 65278, 60652, 51400, 61440, 65520, 45232, 3598, 20046, 48640, 16640, 65470, 16830, 65440, 64000, 65530, 7710, 47802, 49858, 50886]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_17_31 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [49980, 15420, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [49980, 15420, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [49980, 15420, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 33320, 10370, 16660, 60350, 27030, 64764, 52224, 65484, 49164, 3264, 816, 53244, 60652, 51400, 65278, 61440, 65520, 49200, 12480, 780, 62460, 65340, 65440, 64000, 65530, 32800, 17180, 8320, 58300, 25500, 49720, 260, 14530, 64510, 14790, 50886] (by decide +kernel)
  (forall_split (big := [61166, 65450, 33320, 10370, 16660, 60350, 27030, 64764, 52224, 65484, 49164, 3264, 816, 53244, 60652, 51400, 65278, 61440, 65520, 49200, 12480, 780, 62460, 65340, 65440, 64000, 65530, 32800, 17180, 8320, 58300, 25500, 49720, 260, 14530, 64510, 14790, 50886]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_17 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [15420, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [15420, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [15420, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 10280, 33410, 5140, 48830, 38550, 49344, 64764, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 61440, 65520, 15360, 49920, 60, 65340, 49980, 40960, 24320, 65440, 24480, 64000, 65530, 7196, 48316, 40092, 14392, 49858, 50886] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 10280, 33410, 5140, 48830, 38550, 49344, 64764, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 61440, 65520, 15360, 49920, 60, 65340, 49980, 40960, 24320, 65440, 24480, 64000, 65530, 7196, 48316, 40092, 14392, 49858, 50886]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_17_11, (by decide +kernel), MainS2_17_13, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_17_31, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
