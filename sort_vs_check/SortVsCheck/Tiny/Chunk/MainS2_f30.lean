module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_41 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [65440, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [65440, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [65440, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [65450, 43680, 10, 21770, 65484, 52352, 76, 13088, 65516, 13164, 65520, 61600, 80, 3920, 65530, 64160, 90, 1370] (by decide +kernel)
  (forall_split (big := [65450, 43680, 10, 65484, 52352, 65520, 61600, 80, 3920, 65530, 64160, 90, 1370]) (sm := [21770, 76, 13088, 65516, 13164]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_42_16 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [37740, 24480, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [37740, 24480, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [37740, 24480, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 33320, 10370, 4420, 48110, 14790, 40970, 62730, 49344, 64764, 52224, 65484, 57324, 60652, 51400, 65278, 61440, 65520, 36960, 24720, 780, 62460, 25500, 41040, 44880, 37632, 27648, 108, 65388, 40960, 65440, 64000, 65530, 32800, 4940, 8320, 46060, 37480, 260, 26770, 64510, 27030, 41050, 42330] (by decide +kernel)
  (forall_split (big := [10370, 62730, 49344, 64764, 51400, 65278, 61440, 65520, 36960, 24720, 780, 62460, 25500, 41040, 44880, 64000, 65530, 8320, 37480, 260, 26770, 64510, 27030, 41050, 42330]) (sm := [61166, 43520, 65450, 33320, 4420, 48110, 14790, 40970, 52224, 65484, 57324, 60652, 37632, 27648, 108, 65388, 40960, 65440, 32800, 4940, 46060]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_42 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [24480, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [24480, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [24480, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 26214, 43520, 65450, 2720, 40970, 62730, 49344, 64764, 52224, 65484, 19584, 32844, 4896, 57324, 37740, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20640, 41040, 44880, 40960, 65440, 64000, 65530, 23200, 41050, 42330] (by decide +kernel)
  (forall_split (big := [34952, 26214, 2720, 62730, 49344, 64764, 19584, 37740, 32896, 27756, 51400, 65278, 61440, 65520, 20640, 41040, 44880, 64000, 65530, 23200, 41050, 42330]) (sm := [61166, 43520, 65450, 40970, 52224, 65484, 32844, 4896, 57324, 60652, 40960, 65440]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_42_16, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
