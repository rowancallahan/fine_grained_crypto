module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_20 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [13056, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13056, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13056, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 49344, 64764, 15420, 52224, 65484, 13260, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12288, 49392, 768, 62448, 50160, 40960, 24320, 65440, 24480, 64000, 65530, 8192, 4864, 32928, 45984, 37792, 12800, 256, 51450, 64506, 51706] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 13260, 32896, 19532, 60652, 27756, 65520, 40960, 24320, 65440, 24480, 65530, 8192, 4864, 32928, 45984, 37792]) (sm := [49344, 64764, 15420, 52224, 65484, 51400, 65278, 13878, 61440, 12288, 49392, 768, 62448, 50160, 64000, 12800, 256, 51450, 64506, 51706]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_21 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [65484, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [65484, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [65484, 41120, 64250]) := by decide +kernel


end Sort22d
end SortVsCheck
