module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_37_11 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [2720, 4080, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [2720, 4080, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [2720, 4080, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 40970, 45050, 42330, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 2176, 50252, 544, 52972, 50796, 3264, 49164, 53244, 49980, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 61520, 2560, 64240, 64080, 62720, 65440, 62880, 40960, 24320, 24480, 64000, 65530, 43680, 61530, 3920, 45040, 44880, 2800, 61450, 62730] (by decide +kernel)
  (forall_split (big := [61166, 21760, 52224, 13056, 13260, 52972, 3264, 49980, 65278, 62720, 62880]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 40970, 45050, 42330, 49344, 3084, 12336, 64764, 15420, 65484, 2176, 50252, 544, 50796, 49164, 53244, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 61440, 3840, 65520, 61520, 2560, 64240, 64080, 65440, 40960, 24320, 24480, 64000, 65530, 43680, 61530, 3920, 45040, 44880, 2800, 61450, 62730]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_37_13 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [1360, 4080, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [1360, 4080, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [1360, 4080, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 45050, 2720, 40970, 42330, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 1088, 51340, 272, 52700, 51612, 3264, 49164, 53244, 49980, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 80, 61600, 62960, 62880, 64000, 65360, 64080, 40960, 24320, 65440, 24480, 65530, 1530, 42480, 64170, 3920, 45040, 44880, 2800, 61450, 62730] (by decide +kernel)
  (forall_split (big := [34952, 2720, 65484, 13260, 51340, 3264, 49980, 32896, 65360, 64080]) (sm := [8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 45050, 40970, 42330, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 1088, 272, 52700, 51612, 49164, 53244, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 80, 61600, 62960, 62880, 64000, 40960, 24320, 65440, 24480, 65530, 1530, 42480, 64170, 3920, 45040, 44880, 2800, 61450, 62730]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_37_23 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13260, 4080, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 4080, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 4080, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 40970, 45050, 42330, 49344, 64764, 15420, 52224, 65484, 49164, 53244, 49980, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 40960, 24320, 65440, 24480, 64000, 65530, 960, 12300, 3120, 16380, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 45040, 44880, 61450, 62730] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 40970, 45050, 42330, 49344, 64764, 15420, 52224, 65484, 49164, 53244, 49980, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 40960, 24320, 65440, 24480, 64000, 65530, 960, 12300, 3120, 16380, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 45040, 44880, 61450, 62730]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_37_24 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [3264, 4080, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [3264, 4080, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [3264, 4080, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2176, 41514, 1088, 44778, 42602, 40970, 45050, 42330, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 49164, 53244, 49980, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 192, 61488, 3072, 64752, 64560, 62208, 65472, 62400, 40960, 24320, 65440, 24480, 64000, 65530, 128, 3136, 40992, 44256, 44128, 2240, 1024, 62010, 65274, 63034, 3920, 45040, 44880, 61450, 62730] (by decide +kernel)
  (forall_split (big := [61166, 43520, 21760, 44778, 13056, 13260, 49980, 65278, 62208, 62400, 64000, 65274]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 65450, 21930, 2176, 41514, 1088, 42602, 40970, 45050, 42330, 49344, 12336, 64764, 15420, 52224, 65484, 49164, 53244, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 61440, 3840, 65520, 192, 61488, 3072, 64752, 64560, 65472, 40960, 24320, 65440, 24480, 65530, 128, 3136, 40992, 44256, 44128, 2240, 1024, 62010, 63034, 3920, 45040, 44880, 61450, 62730]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_37_26 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [816, 4080, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [816, 4080, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [816, 4080, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 544, 43146, 272, 43962, 43418, 2720, 40970, 1360, 45050, 42330, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 53244, 3264, 49164, 49980, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 48, 61632, 768, 62448, 62400, 64512, 65328, 64560, 40960, 24320, 65440, 24480, 64000, 1280, 65530, 1530, 32, 784, 41088, 41904, 41872, 560, 256, 63690, 64506, 63946, 3920, 45040, 44880, 2800, 61450, 62730] (by decide +kernel)
  (forall_split (big := [34952, 65450, 43146, 2720, 1360, 13260, 3264, 49980, 32896, 65328, 64560, 65440, 41088, 3920]) (sm := [8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 21930, 544, 272, 43962, 43418, 40970, 45050, 42330, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 53244, 49164, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 48, 61632, 768, 62448, 62400, 64512, 40960, 24320, 24480, 64000, 1280, 65530, 1530, 32, 784, 41904, 41872, 560, 256, 63690, 64506, 63946, 45040, 44880, 2800, 61450, 62730]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_37_28 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [49980, 4080, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [49980, 4080, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [49980, 4080, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 33320, 10370, 16660, 60350, 27030, 64764, 52224, 65484, 53244, 60652, 51400, 65278, 61440, 65520, 49200, 12480, 780, 62460, 49920, 15360, 60, 65340, 65440, 64000, 65530, 32800, 17180, 8320, 58300, 25500, 49720, 260, 14530, 64510, 14790, 61450, 62730] (by decide +kernel)
  (forall_split (big := [61166, 65450, 33320, 10370, 16660, 60350, 27030, 64764, 52224, 65484, 53244, 60652, 51400, 65278, 61440, 65520, 49200, 12480, 780, 62460, 49920, 15360, 60, 65340, 65440, 64000, 65530, 32800, 17180, 8320, 58300, 25500, 49720, 260, 14530, 64510, 14790, 61450, 62730]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_37 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [4080, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [4080, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [4080, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2720, 40970, 1360, 45050, 42330, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 3264, 49164, 816, 53244, 49980, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 40960, 24320, 65440, 24480, 64000, 65530, 3920, 45040, 44880, 2800, 61450, 62730] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2720, 40970, 1360, 45050, 42330, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 3264, 49164, 816, 53244, 49980, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 40960, 24320, 65440, 24480, 64000, 65530, 3920, 45040, 44880, 2800, 61450, 62730]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_37_11, (by decide +kernel), MainS2_37_13, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_37_23, MainS2_37_24, (by decide +kernel), MainS2_37_26, (by decide +kernel), MainS2_37_28, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
