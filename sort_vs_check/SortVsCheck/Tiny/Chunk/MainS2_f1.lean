module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_3 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [61166, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [61166, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [61166, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [65450, 64764, 65484, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 60928, 4352, 238, 65518, 4590, 65440, 64000, 65530, 20046, 60138, 5140] (by decide +kernel)
  (forall_split (big := [64764, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 64000, 65530, 60138, 5140]) (sm := [65450, 65484, 60928, 4352, 238, 65518, 4590, 65440, 20046]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_4_24 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [39270, 26214, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [39270, 26214, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [39270, 26214, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 34850, 8840, 4420, 48110, 49344, 64764, 52224, 65484, 34884, 17544, 4386, 56814, 60652, 51400, 65278, 61440, 65520, 36960, 24720, 2310, 63990, 27030, 63222, 65382, 40960, 65440, 64000, 65530, 32800, 6470, 8320, 47590, 14790, 39010, 260, 25240, 64510, 25500, 59110, 50886, 40092] (by decide +kernel)
  (forall_split (big := [49344, 64764, 61440, 65520, 36960, 24720, 2310, 63990, 27030, 63222, 8320, 260, 50886, 40092]) (sm := [61166, 43520, 65450, 34850, 8840, 4420, 48110, 52224, 65484, 34884, 17544, 4386, 56814, 60652, 51400, 65278, 65382, 40960, 65440, 64000, 65530, 32800, 6470, 47590, 14790, 39010, 25240, 64510, 25500, 59110]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_4 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [26214, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [26214, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [26214, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 43520, 65450, 49344, 64764, 52224, 65484, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 24672, 37008, 1542, 63222, 38550, 26112, 39168, 102, 65382, 39270, 40960, 65440, 64000, 65530, 17990, 59110, 50886, 25186, 39064, 40092] (by decide +kernel)
  (forall_split (big := [49344, 64764, 32896, 27756, 65278, 61440, 65520, 24672, 37008, 1542, 63222, 38550, 39270, 50886, 40092]) (sm := [34952, 61166, 43520, 65450, 52224, 65484, 60652, 51400, 26112, 39168, 102, 65382, 40960, 65440, 64000, 65530, 17990, 59110, 25186, 39064]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_4_24, (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
