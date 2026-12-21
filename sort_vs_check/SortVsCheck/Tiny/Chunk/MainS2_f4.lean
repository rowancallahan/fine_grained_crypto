module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_7_10 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [33924, 23130, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [33924, 23130, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [33924, 23130, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 43520, 65450, 10794, 44718, 11822, 49344, 64764, 52224, 65484, 57054, 38550, 60652, 51400, 65278, 61440, 65520, 28784, 62708, 29812, 33792, 31488, 132, 65412, 31620, 42240, 65370, 42330, 40960, 65440, 64000, 65530, 42148, 9252, 31354, 32382] (by decide +kernel)
  (forall_split (big := [61166, 44718, 11822, 57054, 65278, 31488, 31620, 42240, 32382]) (sm := [34952, 43520, 65450, 10794, 49344, 64764, 52224, 65484, 38550, 60652, 51400, 61440, 65520, 28784, 62708, 29812, 33792, 132, 65412, 65370, 42330, 40960, 65440, 64000, 65530, 42148, 9252, 31354]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_7 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [23130, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [23130, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [23130, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 26214, 43520, 65450, 49344, 64764, 52224, 65484, 18504, 33924, 4626, 57054, 38550, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 23040, 42240, 90, 65370, 42330, 40960, 24320, 65440, 24480, 64000, 65530] (by decide +kernel)
  (forall_split (big := [34952, 61166, 26214, 43520, 65450, 49344, 64764, 52224, 65484, 18504, 33924, 4626, 57054, 38550, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 23040, 42240, 90, 65370, 42330, 40960, 24320, 65440, 24480, 64000, 65530]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_7_10, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_8 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [43520, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [43520, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [43520, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [61166, 65450, 49344, 64764, 52224, 65484, 34816, 17612, 8704, 61132, 26316, 60652, 51400, 65278, 61440, 65520, 20720, 2560, 64240, 23280, 65440, 64000, 65530, 43680, 2720, 20730] (by decide +kernel)
  (forall_split (big := [49344, 64764, 65278, 61440, 65520, 20720, 2560, 64240, 23280, 64000, 43680, 2720]) (sm := [61166, 65450, 52224, 65484, 34816, 17612, 8704, 61132, 26316, 60652, 51400, 65440, 65530, 20730]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
