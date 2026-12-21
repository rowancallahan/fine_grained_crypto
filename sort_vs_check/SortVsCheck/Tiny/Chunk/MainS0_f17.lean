module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_37_19 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [15420, 4080, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [15420, 4080, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [15420, 4080, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 10280, 33410, 5140, 48830, 38550, 40970, 45050, 42330, 49344, 64764, 52224, 65484, 49164, 53244, 49980, 32896, 19532, 60652, 27756, 51400, 65278, 61440, 65520, 15360, 49920, 60, 65340, 40960, 24320, 65440, 24480, 64000, 65530, 3120, 12300, 960, 16380, 7196, 48316, 40092, 14392, 49858, 50886, 45040, 44880, 61450, 62730] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 10280, 33410, 5140, 48830, 38550, 40970, 45050, 42330, 27756, 24480, 12300, 40092, 50886, 44880, 62730]) (sm := [49344, 64764, 52224, 65484, 49164, 53244, 49980, 32896, 19532, 60652, 51400, 65278, 61440, 65520, 15360, 49920, 60, 65340, 40960, 24320, 65440, 64000, 65530, 3120, 960, 16380, 7196, 48316, 14392, 49858, 45040, 61450]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_37_23 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 4 [13260, 4080, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [13260, 4080, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [13260, 4080, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 40970, 45050, 42330, 49344, 64764, 15420, 52224, 65484, 49164, 53244, 49980, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 40960, 24320, 65440, 24480, 64000, 65530, 960, 12300, 3120, 16380, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 45040, 44880, 61450, 62730] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 40970, 45050, 42330, 40960, 24480, 65530, 12300, 8320, 260, 44880, 62730]) (sm := [49344, 64764, 15420, 52224, 65484, 49164, 53244, 49980, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 24320, 65440, 64000, 960, 3120, 16380, 4940, 32800, 46060, 37740, 13000, 51250, 64510, 51510, 45040, 61450]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_37 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [4080, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [4080, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [4080, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2720, 40970, 1360, 45050, 42330, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 3264, 49164, 816, 53244, 49980, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 40960, 24320, 65440, 24480, 64000, 65530, 3920, 45040, 44880, 2800, 61450, 62730] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2720, 40970, 1360, 45050, 42330, 15420, 13260, 49980, 8224, 27756, 13878, 40960, 24480, 65530, 44880, 62730]) (sm := [49344, 12336, 64764, 52224, 13056, 65484, 3264, 49164, 816, 53244, 32896, 19532, 60652, 51400, 12850, 65278, 61440, 65520, 24320, 65440, 64000, 3920, 45040, 2800, 61450]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS0_37_19, MainS0_37_23, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_38 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [40960, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [40960, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [40960, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [61166, 43520, 65450, 2730, 49344, 64764, 52224, 65484, 32768, 19660, 8192, 60620, 27852, 60652, 51400, 65278, 61440, 65520, 20720, 65440, 64000, 65530, 23290] (by decide +kernel)
  (forall_split (big := [61166, 43520, 65450, 2730, 49344, 64764, 52224, 65484, 32768, 19660, 8192, 60620, 27852, 60652, 51400, 65278, 61440, 65520, 20720, 65440, 64000, 65530, 23290]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS0_39 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [24320, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [24320, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [24320, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 26214, 43520, 65450, 2560, 41130, 62890, 49344, 64764, 52224, 65484, 19456, 32972, 4864, 57292, 37836, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20480, 41200, 45040, 40960, 65440, 24480, 64000, 65530, 23040, 41210, 42490] (by decide +kernel)
  (forall_split (big := [34952, 61166, 26214, 43520, 65450, 2560, 41130, 62890, 52224, 57292, 51400, 65278, 61440, 20480, 41200, 40960, 64000, 65530, 23040, 41210, 42490]) (sm := [49344, 64764, 65484, 19456, 32972, 4864, 37836, 32896, 60652, 27756, 65520, 45040, 65440, 24480]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
