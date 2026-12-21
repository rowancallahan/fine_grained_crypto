module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_26 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [60652, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [60652, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [60652, 41120, 64250]) := by decide +kernel

theorem MainS0_27 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [27756, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [27756, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [27756, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 43520, 65450, 10280, 33410, 50886, 49344, 64764, 52224, 65484, 32896, 60652, 51400, 65278, 61440, 65520, 24672, 37008, 40092, 27648, 37632, 108, 65388, 37740, 40960, 65440, 64000, 65530, 26728, 37522, 38550] (by decide +kernel)
  (forall_split (big := [34952, 61166, 43520, 65450, 10280, 33410, 50886, 51400, 65278, 61440, 24672, 40092, 27648, 37740, 40960, 64000, 65530, 26728, 37522, 38550]) (sm := [49344, 64764, 52224, 65484, 32896, 60652, 65520, 37008, 37632, 108, 65388, 65440]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_28 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [51400, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [51400, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [51400, 41120, 64250]) := by decide +kernel


end Sort22d
end SortVsCheck
