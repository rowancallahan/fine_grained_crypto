module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_27_24 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [37740, 27756, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [37740, 27756, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [37740, 27756, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 33320, 10370, 4420, 48110, 14790, 50886, 49344, 64764, 52224, 65484, 32844, 19584, 4896, 57324, 60652, 51400, 65278, 61440, 65520, 36960, 24720, 780, 62460, 25500, 40092, 65388, 40960, 65440, 64000, 65530, 32800, 4940, 8320, 46060, 37480, 260, 26770, 64510, 27030, 38550] (by decide +kernel)
  (forall_split (big := [10370, 50886, 49344, 64764, 51400, 65278, 61440, 65520, 36960, 24720, 780, 62460, 25500, 40092, 64000, 65530, 8320, 37480, 260, 26770, 64510, 27030, 38550]) (sm := [61166, 43520, 65450, 33320, 4420, 48110, 14790, 52224, 65484, 32844, 19584, 4896, 57324, 60652, 65388, 40960, 65440, 32800, 4940, 46060]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_27 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [27756, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [27756, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [27756, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 43520, 65450, 10280, 33410, 50886, 49344, 64764, 52224, 65484, 32896, 60652, 51400, 65278, 61440, 65520, 24672, 37008, 40092, 27648, 37632, 108, 65388, 37740, 40960, 65440, 64000, 65530, 26728, 37522, 38550] (by decide +kernel)
  (forall_split (big := [34952, 33410, 50886, 49344, 64764, 32896, 51400, 65278, 61440, 65520, 24672, 37008, 40092, 65388, 37740, 64000, 65530, 26728, 37522, 38550]) (sm := [61166, 43520, 65450, 10280, 52224, 65484, 60652, 27648, 37632, 108, 40960, 65440]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_27_24, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_28 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [51400, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [51400, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [51400, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [61166, 65450, 16448, 60138, 25186, 64764, 52224, 65484, 60652, 65278, 61440, 65520, 2056, 63736, 14392, 51200, 14080, 200, 65480, 14280, 65440, 64000, 65530, 18504, 59624, 26728] (by decide +kernel)
  (forall_split (big := [61166, 16448, 60138, 64764, 60652, 65278, 61440, 65520, 2056, 63736, 14392, 65440, 18504, 59624, 26728]) (sm := [65450, 25186, 52224, 65484, 51200, 14080, 200, 65480, 14280, 64000, 65530]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
