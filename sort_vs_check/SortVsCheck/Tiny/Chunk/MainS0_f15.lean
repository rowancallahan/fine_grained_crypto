module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_30_19 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [13260, 12850, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13260, 12850, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13260, 12850, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 47802, 39064, 49344, 64764, 15420, 52224, 65484, 65278, 32896, 19532, 60652, 27756, 51400, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62194, 49858, 52480, 65330, 52530, 40960, 24320, 65440, 24480, 64000, 65530, 460, 13310, 510, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 45746, 37522] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 47802, 39064, 32896, 19532, 60652, 27756, 65520, 780, 62194, 40960, 24320, 65440, 24480, 65530, 8320, 4940, 32800, 46060, 37740, 260, 45746, 37522]) (sm := [49344, 64764, 15420, 52224, 65484, 65278, 51400, 13878, 61440, 12480, 49200, 62460, 49980, 49858, 52480, 65330, 52530, 64000, 460, 13310, 510, 13000, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_30 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [12850, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [12850, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [12850, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 4112, 47802, 39064, 49344, 64764, 15420, 52224, 13056, 65484, 13260, 65278, 32896, 19532, 60652, 27756, 51400, 13878, 61440, 65520, 514, 62194, 49858, 12800, 52480, 50, 65330, 52530, 40960, 24320, 65440, 24480, 64000, 65530, 4626, 45746, 37522] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 4112, 47802, 39064, 13260, 32896, 19532, 60652, 27756, 65520, 514, 62194, 40960, 24320, 65440, 24480, 65530, 4626, 45746, 37522]) (sm := [49344, 64764, 15420, 52224, 13056, 65484, 65278, 51400, 13878, 61440, 49858, 12800, 52480, 50, 65330, 52530, 64000]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_30_19, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_31 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [65278, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [65278, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [65278, 41120, 64250]) := by decide +kernel

theorem MainS0_32 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [13878, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13878, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13878, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 5140, 48830, 40092, 49344, 64764, 15420, 52224, 65484, 51400, 65278, 32896, 19532, 60652, 27756, 61440, 65520, 1542, 63222, 50886, 13824, 51456, 54, 65334, 51510, 40960, 24320, 65440, 24480, 64000, 65530, 5654, 46774, 38550] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 5140, 48830, 40092, 15420, 32896, 19532, 60652, 27756, 65520, 1542, 50886, 54, 51510, 40960, 24320, 65440, 24480, 65530, 5654, 46774, 38550]) (sm := [49344, 64764, 52224, 65484, 51400, 65278, 61440, 63222, 13824, 51456, 65334, 64000]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_33 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [61440, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [61440, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [61440, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [65450, 2730, 20480, 64170, 23210, 64764, 65484, 49152, 3276, 12288, 64716, 15564, 65278, 65520, 65440, 64000, 65530, 61600, 20640, 2810] (by decide +kernel)
  (forall_split (big := [65450, 2730, 20480, 64170, 23210, 65520, 65440, 64000, 65530, 61600, 20640]) (sm := [64764, 65484, 49152, 3276, 12288, 64716, 15564, 65278, 2810]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
