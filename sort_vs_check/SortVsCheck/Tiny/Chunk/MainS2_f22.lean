module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_32_33 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [51510, 13878, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [51510, 13878, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [51510, 13878, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 34850, 8840, 16660, 60350, 25500, 64764, 52224, 65484, 51204, 1224, 306, 52734, 65278, 60652, 61440, 65520, 49200, 12480, 2310, 63990, 14790, 63222, 65334, 65440, 64000, 65530, 32800, 18710, 8320, 59830, 27030, 51250, 260, 13000, 64510] (by decide +kernel)
  (forall_split (big := [16660, 64764, 60652, 61440, 65520, 49200, 12480, 2310, 63990, 14790, 63222, 65440, 32800, 18710, 8320, 59830, 27030, 260]) (sm := [61166, 65450, 34850, 8840, 60350, 25500, 52224, 65484, 51204, 1224, 306, 52734, 65278, 65334, 64000, 65530, 51250, 13000, 64510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_32 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [13878, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13878, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13878, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 5140, 48830, 40092, 49344, 64764, 15420, 52224, 65484, 51400, 65278, 32896, 19532, 60652, 27756, 61440, 65520, 1542, 63222, 50886, 13824, 51456, 54, 65334, 51510, 40960, 24320, 65440, 24480, 64000, 65530, 5654, 46774, 38550] (by decide +kernel)
  (forall_split (big := [61166, 26214, 20560, 23130, 21760, 21930, 48830, 40092, 49344, 64764, 15420, 65278, 32896, 19532, 60652, 27756, 61440, 65520, 1542, 63222, 50886, 51456, 51510, 40960, 24320, 65440, 24480, 5654, 46774, 38550]) (sm := [34952, 17476, 43520, 65450, 5140, 52224, 65484, 51400, 13824, 54, 65334, 64000, 65530]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_32_33, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
