module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_7 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [23130, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [23130, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [23130, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 26214, 43520, 65450, 49344, 64764, 52224, 65484, 18504, 33924, 4626, 57054, 38550, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 23040, 42240, 90, 65370, 42330, 40960, 24320, 65440, 24480, 64000, 65530] (by decide +kernel)
  (forall_split (big := [34952, 61166, 26214, 43520, 65450, 49344, 64764, 52224, 65484, 18504, 33924, 4626, 57054, 38550, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 23040, 42240, 90, 65370, 42330, 40960, 24320, 65440, 24480, 64000, 65530]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_8 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [43520, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [43520, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [43520, 41120, 64250]) := by decide +kernel


end Sort22d
end SortVsCheck
