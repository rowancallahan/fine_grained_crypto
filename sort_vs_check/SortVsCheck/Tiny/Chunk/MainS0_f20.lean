module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_42_2 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [26214, 24480, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [26214, 24480, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [26214, 24480, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 43520, 65450, 40970, 62730, 49344, 64764, 52224, 65484, 32844, 57324, 37740, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 24672, 37008, 1542, 63222, 38550, 41040, 44880, 26112, 39168, 102, 65382, 39270, 40960, 65440, 64000, 65530, 17952, 8262, 6528, 32742, 14790, 17990, 59110, 50886, 25186, 39064, 40092, 41050, 42330] (by decide +kernel)
  (forall_split (big := [37740, 39270, 8262, 14790]) (sm := [34952, 61166, 43520, 65450, 40970, 62730, 49344, 64764, 52224, 65484, 32844, 57324, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 24672, 37008, 1542, 63222, 38550, 41040, 44880, 26112, 39168, 102, 65382, 40960, 65440, 64000, 65530, 17952, 6528, 32742, 17990, 59110, 50886, 25186, 39064, 40092, 41050, 42330]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_42_16 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [37740, 24480, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [37740, 24480, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [37740, 24480, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 33320, 10370, 4420, 48110, 14790, 40970, 62730, 49344, 64764, 52224, 65484, 57324, 60652, 51400, 65278, 61440, 65520, 36960, 24720, 780, 62460, 25500, 41040, 44880, 37632, 27648, 108, 65388, 40960, 65440, 64000, 65530, 32800, 4940, 8320, 46060, 37480, 260, 26770, 64510, 27030, 41050, 42330] (by decide +kernel)
  (forall_split (big := [61166, 43520, 65450, 33320, 10370, 4420, 48110, 14790, 40970, 62730, 51400, 65278, 24720, 44880, 64000, 65530, 8320, 37480, 260, 26770, 64510, 27030, 41050, 42330]) (sm := [49344, 64764, 52224, 65484, 57324, 60652, 61440, 65520, 36960, 780, 62460, 25500, 41040, 37632, 27648, 108, 65388, 40960, 65440, 32800, 4940, 46060]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_42 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [24480, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [24480, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [24480, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 26214, 43520, 65450, 2720, 40970, 62730, 49344, 64764, 52224, 65484, 19584, 32844, 4896, 57324, 37740, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20640, 41040, 44880, 40960, 65440, 64000, 65530, 23200, 41050, 42330] (by decide +kernel)
  (forall_split (big := [34952, 61166, 26214, 43520, 65450, 2720, 40970, 62730, 57324, 37740, 27756, 51400, 65278, 61440, 41040, 44880, 40960, 64000, 65530, 23200, 41050, 42330]) (sm := [49344, 64764, 52224, 65484, 19584, 32844, 4896, 32896, 60652, 65520, 20640, 65440]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), MainS0_42_2, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_42_16, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
