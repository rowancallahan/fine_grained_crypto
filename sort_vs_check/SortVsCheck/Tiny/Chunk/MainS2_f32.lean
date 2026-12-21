module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_44_0 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [34952, 1280, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [34952, 1280, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [34952, 1280, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 44970, 49344, 64764, 52224, 65484, 51404, 52684, 51660, 60652, 51400, 65278, 61440, 65520, 28784, 2056, 63736, 30840, 62960, 34816, 30464, 136, 65416, 30600, 64000, 40960, 65440, 65530, 36232, 43176, 10280, 29298, 42400] (by decide +kernel)
  (forall_split (big := [61166, 49344, 64764, 52684, 60652, 51400, 65278, 61440, 65520, 28784, 2056, 63736, 30840, 62960, 40960, 65440, 43176, 10280, 42400]) (sm := [43520, 65450, 44970, 52224, 65484, 51404, 51660, 34816, 30464, 136, 65416, 30600, 64000, 65530, 36232, 29298]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_44_21_10 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [8840, 13260, 1280, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [8840, 13260, 1280, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [8840, 13260, 1280, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 34850, 48110, 39270, 44970, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 136, 52292, 8704, 61132, 60996, 51404, 52684, 51660, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 520, 62200, 53880, 12480, 49200, 62460, 49980, 62960, 56576, 65416, 56712, 64000, 40960, 24320, 65440, 24480, 65530, 10120, 32800, 41640, 33320, 55410, 13004, 14284, 14028, 46060, 37740, 13000, 51250, 64510, 51510, 42400] (by decide +kernel)
  (forall_split (big := [20560, 23130, 21760, 49344, 12336, 64764, 15420, 52684, 32896, 19532, 60652, 27756, 61440, 65520, 53360, 520, 62200, 53880, 12480, 49200, 62460, 49980, 62960, 40960, 24320, 65440, 24480, 32800, 41640, 33320, 46060, 37740, 13000, 42400]) (sm := [34952, 17476, 61166, 26214, 43520, 65450, 21930, 34850, 48110, 39270, 44970, 52224, 13056, 65484, 136, 52292, 8704, 61132, 60996, 51404, 51660, 51400, 12850, 65278, 13878, 56576, 65416, 56712, 64000, 65530, 10120, 55410, 13004, 14284, 14028, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_44_21_24 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [32896, 13260, 1280, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [32896, 13260, 1280, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [32896, 13260, 1280, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 61166, 43520, 65450, 10794, 34850, 48110, 39270, 44970, 49344, 64764, 52224, 65484, 51404, 52684, 51660, 60652, 51400, 65278, 61440, 65520, 28784, 49200, 62460, 49980, 62960, 32768, 32512, 128, 65408, 32640, 64000, 40960, 65440, 65530, 13132, 46028, 45900, 34176, 31354, 46060, 37740, 51250, 64510, 51510, 42400] (by decide +kernel)
  (forall_split (big := [34952, 61166, 43520, 65450, 10794, 34850, 48110, 39270, 44970, 49344, 64764, 52224, 65484, 51404, 52684, 51660, 60652, 51400, 65278, 61440, 65520, 28784, 49200, 62460, 49980, 62960, 32768, 32512, 128, 65408, 32640, 64000, 40960, 65440, 65530, 13132, 46028, 45900, 34176, 31354, 46060, 37740, 51250, 64510, 51510, 42400]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_44_21_48 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [8320, 13260, 1280, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [8320, 13260, 1280, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [8320, 13260, 1280, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35370, 8840, 34850, 48110, 39270, 44970, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 128, 52300, 8192, 60620, 60492, 51404, 52684, 51660, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 12480, 49200, 62460, 49980, 62960, 57088, 65408, 57216, 64000, 40960, 24320, 65440, 24480, 65530, 9600, 32800, 55930, 13004, 14284, 14028, 46060, 37740, 13000, 51250, 64510, 51510, 42400] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35370, 8840, 34850, 48110, 39270, 44970, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 128, 52300, 8192, 60620, 60492, 51404, 52684, 51660, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 12480, 49200, 62460, 49980, 62960, 57088, 65408, 57216, 64000, 40960, 24320, 65440, 24480, 65530, 9600, 32800, 55930, 13004, 14284, 14028, 46060, 37740, 13000, 51250, 64510, 51510, 42400]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_44_21 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13260, 1280, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 1280, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 1280, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 44970, 49344, 64764, 15420, 52224, 65484, 51404, 52684, 51660, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62960, 64000, 40960, 24320, 65440, 24480, 65530, 13004, 14284, 14028, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 42400] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 44970, 49344, 64764, 15420, 52224, 65484, 51404, 52684, 51660, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62960, 64000, 40960, 24320, 65440, 24480, 65530, 13004, 14284, 14028, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 42400]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_44_21_10, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_44_21_24, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_44_21_48, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_44_27 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [32896, 1280, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [32896, 1280, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [32896, 1280, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 43520, 65450, 10794, 44970, 49344, 64764, 52224, 65484, 51404, 52684, 51660, 60652, 51400, 65278, 61440, 65520, 28784, 62960, 32768, 32512, 128, 65408, 32640, 64000, 40960, 65440, 65530, 34176, 31354, 42400] (by decide +kernel)
  (forall_split (big := [34952, 61166, 43520, 65450, 10794, 44970, 49344, 64764, 52224, 65484, 51404, 52684, 51660, 60652, 51400, 65278, 61440, 65520, 28784, 62960, 32768, 32512, 128, 65408, 32640, 64000, 40960, 65440, 65530, 34176, 31354, 42400]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_44_39 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [4080, 1280, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [4080, 1280, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [4080, 1280, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2720, 40970, 1360, 45050, 42330, 44970, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 3264, 49164, 816, 53244, 49980, 51404, 52684, 51660, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 62960, 64000, 40960, 24320, 65440, 24480, 65530, 2800, 3920, 45040, 44880, 61450, 62730, 42400] (by decide +kernel)
  (forall_split (big := [34952, 2720, 13260, 3264, 49980, 32896]) (sm := [8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 40970, 1360, 45050, 42330, 44970, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 49164, 816, 53244, 51404, 52684, 51660, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 62960, 64000, 40960, 24320, 65440, 24480, 65530, 2800, 3920, 45040, 44880, 61450, 62730, 42400]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_44_45 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [24480, 1280, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [24480, 1280, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [24480, 1280, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 43520, 65450, 2720, 40970, 62730, 44970, 49344, 64764, 52224, 65484, 19584, 32844, 4896, 57324, 37740, 51404, 52684, 51660, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20640, 41040, 44880, 62960, 40960, 65440, 64000, 65530, 23200, 41050, 42330, 42400] (by decide +kernel)
  (forall_split (big := [34952, 26214, 2720, 19584, 37740, 32896, 27756]) (sm := [61166, 43520, 65450, 40970, 62730, 44970, 49344, 64764, 52224, 65484, 32844, 4896, 57324, 51404, 52684, 51660, 60652, 51400, 65278, 61440, 65520, 20640, 41040, 44880, 62960, 40960, 65440, 64000, 65530, 23200, 41050, 42330, 42400]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_44 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [1280, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [1280, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [1280, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44970, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 1024, 51404, 256, 52684, 51660, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62960, 64000, 40960, 24320, 65440, 24480, 65530, 1530, 42400] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44970, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 1024, 51404, 256, 52684, 51660, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62960, 64000, 40960, 24320, 65440, 24480, 65530, 1530, 42400]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [MainS2_44_0, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_44_21, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_44_27, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_44_39, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_44_45, (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
