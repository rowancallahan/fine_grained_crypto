module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_12_14 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [39270, 21930, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [39270, 21930, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [39270, 21930, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 34850, 8840, 4420, 48110, 49344, 64764, 52224, 65484, 56814, 60652, 51400, 65278, 61440, 65520, 36960, 24720, 2310, 63990, 27030, 41040, 62970, 42330, 39168, 26112, 102, 65382, 40960, 65440, 64000, 65530, 32800, 6470, 8320, 47590, 14790, 39010, 260, 25240, 64510, 25500, 62890, 62730, 43600, 44880] (by decide +kernel)
  (forall_split (big := [61166, 43520, 65450, 34850, 8840, 4420, 48110, 49344, 64764, 52224, 65484, 56814, 60652, 51400, 65278, 61440, 65520, 36960, 24720, 2310, 63990, 27030, 41040, 62970, 42330, 39168, 26112, 102, 65382, 40960, 65440, 64000, 65530, 32800, 6470, 8320, 47590, 14790, 39010, 260, 25240, 64510, 25500, 62890, 62730, 43600, 44880]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_12 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [21930, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [21930, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [21930, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 26214, 23130, 43520, 65450, 49344, 64764, 52224, 65484, 17544, 34884, 4386, 56814, 39270, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20640, 41040, 1290, 62970, 42330, 40960, 24320, 65440, 24480, 64000, 65530, 21770, 62890, 62730, 20650, 43600, 44880] (by decide +kernel)
  (forall_split (big := [34952, 61166, 26214, 23130, 43520, 65450, 49344, 64764, 52224, 65484, 17544, 34884, 4386, 56814, 39270, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20640, 41040, 1290, 62970, 42330, 40960, 24320, 65440, 24480, 64000, 65530, 21770, 62890, 62730, 20650, 43600, 44880]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_12_14, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_13 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [49344, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [49344, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [49344, 41120, 64250]) := by decide +kernel


end Sort22d
end SortVsCheck
