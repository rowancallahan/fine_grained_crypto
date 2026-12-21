module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_19_3 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [61166, 204, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [61166, 204, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [61166, 204, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 64764, 65484, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 61488, 61692, 61500, 60928, 4352, 238, 65518, 4590, 65440, 64000, 65530, 60962, 20046, 60138, 5140, 64050, 64254, 64054] (by decide +kernel)
  (forall_split (big := [64764, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 61488, 61692, 61500, 60138]) (sm := [65450, 65484, 60928, 4352, 238, 65518, 4590, 65440, 64000, 65530, 60962, 20046, 5140, 64050, 64254, 64054]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_19_9 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [21760, 204, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [21760, 204, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [21760, 204, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 23130, 43520, 65450, 21930, 43554, 43758, 43622, 49344, 64764, 52224, 65484, 17408, 35020, 4352, 56780, 39372, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20480, 41200, 62960, 42480, 61488, 61692, 61500, 40960, 24320, 65440, 24480, 64000, 65530, 21964, 62880, 43770, 45050, 40992, 41196, 41068, 64050, 64254, 64054] (by decide +kernel)
  (forall_split (big := [23130, 49344, 64764, 65278, 61440, 65520, 20480, 41200, 62960, 42480, 61488, 61692, 61500, 24320, 43770]) (sm := [34952, 61166, 26214, 43520, 65450, 21930, 43554, 43758, 43622, 52224, 65484, 17408, 35020, 4352, 56780, 39372, 32896, 60652, 27756, 51400, 40960, 65440, 24480, 64000, 65530, 21964, 62880, 45050, 40992, 41196, 41068, 64050, 64254, 64054]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_19_18 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [3084, 204, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [3084, 204, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [3084, 204, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2056, 41634, 44718, 42662, 43554, 43758, 43622, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61488, 61692, 61500, 3072, 62208, 65292, 62220, 40960, 24320, 65440, 24480, 64000, 65530, 3276, 3264, 44204, 62194, 63222, 40992, 41196, 41068, 64050, 64254, 64054] (by decide +kernel)
  (forall_split (big := [61166, 21760, 44718, 13056, 13260, 65278, 62208, 62220]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 2056, 41634, 42662, 43554, 43758, 43622, 49344, 12336, 64764, 15420, 52224, 65484, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 61440, 3840, 65520, 4080, 61488, 61692, 61500, 3072, 65292, 40960, 24320, 65440, 24480, 64000, 65530, 3276, 3264, 44204, 62194, 63222, 40992, 41196, 41068, 64050, 64254, 64054]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_19_23 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13056, 204, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13056, 204, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13056, 204, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 43554, 43758, 43622, 49344, 64764, 15420, 52224, 65484, 13260, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12288, 49392, 768, 62448, 50160, 61488, 61692, 61500, 40960, 24320, 65440, 24480, 64000, 65530, 8192, 4864, 32928, 45984, 37792, 12800, 256, 51450, 64506, 51706, 40992, 41196, 41068, 64050, 64254, 64054] (by decide +kernel)
  (forall_split (big := [20560, 23130, 49344, 64764, 15420, 61440, 65520, 12288, 49392, 768, 62448, 50160, 61488, 61692, 61500, 256]) (sm := [34952, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 43554, 43758, 43622, 52224, 65484, 13260, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 40960, 24320, 65440, 24480, 64000, 65530, 8192, 4864, 32928, 45984, 37792, 12800, 51450, 64506, 51706, 40992, 41196, 41068, 64050, 64254, 64054]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_19_25 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13260, 204, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 204, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 204, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 43554, 43758, 43622, 49344, 64764, 15420, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 61488, 61692, 61500, 40960, 24320, 65440, 24480, 64000, 65530, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 40992, 41196, 41068, 64050, 64254, 64054] (by decide +kernel)
  (forall_split (big := [20560, 23130, 49344, 64764, 15420, 32896, 65278, 61440, 65520, 12480, 49200, 780, 62460, 49980, 61488, 61692, 61500, 8320, 260]) (sm := [34952, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 43554, 43758, 43622, 52224, 65484, 19532, 60652, 27756, 51400, 13878, 40960, 24320, 65440, 24480, 64000, 65530, 4940, 32800, 46060, 37740, 13000, 51250, 64510, 51510, 40992, 41196, 41068, 64050, 64254, 64054]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_19_40 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [4080, 204, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [4080, 204, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [4080, 204, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2720, 40970, 1360, 45050, 42330, 43554, 43758, 43622, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 3264, 49164, 816, 53244, 49980, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 61488, 61692, 61500, 40960, 24320, 65440, 24480, 64000, 65530, 3888, 4092, 3900, 3920, 45040, 44880, 2800, 61450, 62730, 40992, 41196, 41068, 64050, 64254, 64054] (by decide +kernel)
  (forall_split (big := [61166, 21760, 1360, 13056, 13260, 816, 49980, 65278]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 2720, 40970, 45050, 42330, 43554, 43758, 43622, 49344, 12336, 64764, 15420, 52224, 65484, 3264, 49164, 53244, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 61440, 65520, 61488, 61692, 61500, 40960, 24320, 65440, 24480, 64000, 65530, 3888, 4092, 3900, 3920, 45040, 44880, 2800, 61450, 62730, 40992, 41196, 41068, 64050, 64254, 64054]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_19_51 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [1280, 204, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [1280, 204, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [1280, 204, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44970, 43554, 43758, 43622, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 1024, 51404, 256, 52684, 51660, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62960, 61488, 61692, 61500, 64000, 40960, 24320, 65440, 24480, 65530, 1530, 1484, 42400, 40992, 41196, 41068, 64050, 64254, 64054] (by decide +kernel)
  (forall_split (big := [61166, 2570, 20560, 23130, 21760, 49344, 3084, 12336, 64764, 15420, 13260, 256, 52684, 32896, 19532, 8224, 60652, 27756, 65278, 61440, 3840, 65520, 4080, 62960, 61488, 61692, 61500, 40960, 24320, 65440, 24480, 42400, 40992, 41196, 41068]) (sm := [34952, 8738, 17476, 26214, 43520, 65450, 21930, 44970, 43554, 43758, 43622, 52224, 13056, 65484, 1024, 51404, 51660, 51400, 12850, 13878, 64000, 65530, 1530, 1484, 64050, 64254, 64054]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_19_55 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [128, 204, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [128, 204, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [128, 204, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 170, 21760, 65450, 21930, 43562, 136, 43554, 43758, 43622, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 52300, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 61552, 192, 61488, 61692, 61500, 65408, 40960, 24320, 160, 65440, 24480, 64000, 1280, 250, 65530, 1530, 40992, 64122, 41196, 41068, 200, 64050, 64254, 64054] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 65278, 1280]) (sm := [34952, 8738, 17476, 26214, 2570, 20560, 23130, 43520, 170, 65450, 21930, 43562, 136, 43554, 43758, 43622, 49344, 3084, 12336, 64764, 15420, 52224, 65484, 52300, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 13878, 61440, 240, 3840, 65520, 4080, 61552, 192, 61488, 61692, 61500, 65408, 40960, 24320, 160, 65440, 24480, 64000, 250, 65530, 1530, 40992, 64122, 41196, 41068, 200, 64050, 64254, 64054]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_19 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [204, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [204, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [204, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 136, 43554, 68, 43758, 43622, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 192, 61488, 12, 61692, 61500, 40960, 24320, 65440, 24480, 64000, 1280, 250, 65530, 1530, 128, 76, 40992, 41196, 41068, 200, 4, 64050, 64254, 64054] (by decide +kernel)
  (forall_split (big := [61166, 2570, 20560, 23130, 21760, 49344, 3084, 12336, 64764, 15420, 13056, 13260, 32896, 19532, 8224, 60652, 27756, 65278, 61440, 240, 3840, 65520, 4080, 192, 61488, 12, 61692, 61500, 40960, 24320, 65440, 24480, 1280, 128, 76, 40992, 41196, 41068]) (sm := [34952, 8738, 17476, 26214, 43520, 65450, 21930, 136, 43554, 68, 43758, 43622, 52224, 65484, 51400, 1028, 12850, 13878, 64000, 250, 65530, 1530, 200, 4, 64050, 64254, 64054]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [MainS2_19_3, (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_19_9, (by decide +kernel), MainS2_19_18, (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_19_23, MainS2_19_25, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_19_40, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_19_51, MainS2_19_55, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
