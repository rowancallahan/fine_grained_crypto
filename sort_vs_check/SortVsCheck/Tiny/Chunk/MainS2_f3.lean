module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_6 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [20560, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [20560, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [20560, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 26214, 23130, 43520, 21760, 65450, 21930, 49344, 64764, 52224, 65484, 16448, 35980, 4112, 56540, 40092, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20480, 44800, 80, 65360, 44880, 40960, 24320, 65440, 24480, 64000, 65530] (by decide +kernel)
  (forall_split (big := [34952, 61166, 26214, 23130, 43520, 21760, 65450, 21930, 49344, 64764, 52224, 65484, 16448, 35980, 4112, 56540, 40092, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20480, 44800, 80, 65360, 44880, 40960, 24320, 65440, 24480, 64000, 65530]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
