module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_30_19 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13260, 12850, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 12850, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 12850, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 47802, 39064, 49344, 64764, 15420, 52224, 65484, 65278, 32896, 19532, 60652, 27756, 51400, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62194, 49858, 52480, 65330, 52530, 40960, 24320, 65440, 24480, 64000, 65530, 460, 13310, 510, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 45746, 37522] (by decide +kernel)
  (forall_split (big := [61166, 20560, 23130, 21760, 4420, 47802, 49344, 64764, 15420, 65484, 65278, 32896, 19532, 60652, 27756, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62194, 49858, 52480, 40960, 24320, 65440, 24480, 460, 510, 8320, 4940, 32800, 46060, 37740, 260, 45746, 37522]) (sm := [34952, 17476, 26214, 43520, 65450, 21930, 8840, 34850, 48110, 39270, 39064, 52224, 51400, 13878, 65330, 52530, 64000, 65530, 13310, 13000, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_30 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [12850, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [12850, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [12850, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 4112, 47802, 39064, 49344, 64764, 15420, 52224, 13056, 65484, 13260, 65278, 32896, 19532, 60652, 27756, 51400, 13878, 61440, 65520, 514, 62194, 49858, 12800, 52480, 50, 65330, 52530, 40960, 24320, 65440, 24480, 64000, 65530, 4626, 45746, 37522] (by decide +kernel)
  (forall_split (big := [61166, 20560, 23130, 21760, 4112, 47802, 49344, 64764, 15420, 13056, 65484, 13260, 65278, 32896, 19532, 60652, 27756, 61440, 65520, 514, 62194, 49858, 52480, 40960, 24320, 65440, 24480, 4626, 45746, 37522]) (sm := [34952, 17476, 26214, 43520, 65450, 21930, 39064, 52224, 51400, 13878, 12800, 50, 65330, 52530, 64000, 65530]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_30_19, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
