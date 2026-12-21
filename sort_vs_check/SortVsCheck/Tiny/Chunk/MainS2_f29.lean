module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_40_3 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [61166, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [61166, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [61166, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 64764, 65484, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 61520, 60928, 4352, 238, 65518, 4590, 65440, 64000, 65530, 61006, 20046, 60138, 5140, 64090] (by decide +kernel)
  (forall_split (big := [64764, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 61520, 64000, 65530, 60138, 5140, 64090]) (sm := [65450, 65484, 60928, 4352, 238, 65518, 4590, 65440, 61006, 20046]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_5 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [2570, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [2570, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [2570, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 2056, 50372, 514, 52942, 50886, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61520, 2560, 62720, 10, 65290, 62730, 65440, 40960, 24320, 24480, 64000, 65530, 2730, 64090] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 52942, 65278, 62720]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 65484, 2056, 50372, 514, 50886, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 61440, 3840, 65520, 4080, 61520, 2560, 10, 65290, 62730, 65440, 40960, 24320, 24480, 64000, 65530, 2730, 64090]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_9 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [170, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [170, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [170, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 136, 52292, 34, 52462, 52326, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 61520, 10, 61690, 61530, 65440, 40960, 24320, 24480, 64000, 1280, 250, 65530, 1530, 41130, 40970, 64080, 64090] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 65278, 1280]) (sm := [34952, 8738, 17476, 26214, 2570, 20560, 23130, 43520, 65450, 21930, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 204, 65484, 136, 52292, 34, 52462, 52326, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 13878, 61440, 240, 3840, 65520, 4080, 61520, 10, 61690, 61530, 65440, 40960, 24320, 24480, 64000, 250, 65530, 1530, 41130, 40970, 64080, 64090]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_10 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [21760, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [21760, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [21760, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 23130, 43520, 65450, 21930, 43530, 49344, 64764, 52224, 65484, 17408, 35020, 4352, 56780, 39372, 52300, 52460, 52332, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20480, 41200, 62960, 42480, 61520, 65440, 40960, 24320, 24480, 64000, 65530, 21920, 62880, 43770, 45050, 64090] (by decide +kernel)
  (forall_split (big := [34952, 23130, 49344, 64764, 52300, 32896, 51400, 65278, 61440, 65520, 20480, 41200, 62960, 42480, 61520, 24320, 64000, 65530, 43770, 45050, 64090]) (sm := [61166, 26214, 43520, 65450, 21930, 43530, 52224, 65484, 17408, 35020, 4352, 56780, 39372, 52460, 52332, 60652, 27756, 65440, 40960, 24480, 21920, 62880]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_15 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [3084, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [3084, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [3084, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2056, 41634, 44718, 42662, 43530, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61520, 3072, 62208, 12, 65292, 62220, 65440, 40960, 24320, 24480, 64000, 65530, 3244, 44204, 62194, 63222, 64090] (by decide +kernel)
  (forall_split (big := [61166, 21760, 44718, 13056, 13260, 65278, 62208, 62220]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 2056, 41634, 42662, 43530, 49344, 12336, 64764, 15420, 52224, 65484, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 61440, 3840, 65520, 4080, 61520, 3072, 12, 65292, 65440, 40960, 24320, 24480, 64000, 65530, 3244, 44204, 62194, 63222, 64090]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_21 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13056, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13056, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13056, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 43530, 49344, 64764, 15420, 52224, 65484, 13260, 52300, 52460, 52332, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12288, 49392, 768, 62448, 50160, 61520, 65440, 40960, 24320, 24480, 64000, 65530, 13216, 8192, 4864, 32928, 45984, 37792, 12800, 256, 51450, 64506, 51706, 64090] (by decide +kernel)
  (forall_split (big := [34952, 20560, 23130, 49344, 64764, 15420, 13260, 52300, 32896, 51400, 65278, 13878, 61440, 65520, 12288, 49392, 768, 62448, 50160, 61520, 64000, 65530, 12800, 256, 51450, 64506, 51706, 64090]) (sm := [17476, 61166, 26214, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 43530, 52224, 65484, 52460, 52332, 19532, 60652, 27756, 65440, 40960, 24320, 24480, 13216, 8192, 4864, 32928, 45984, 37792]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_23_12 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [4420, 13260, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [4420, 13260, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [4420, 13260, 160, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 48110, 8840, 34850, 39270, 43530, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 68, 52360, 4352, 56780, 56712, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 4160, 57520, 61940, 57780, 12480, 49200, 62460, 49980, 61520, 60928, 65348, 60996, 65440, 40960, 24320, 24480, 64000, 65530, 4580, 45540, 60090, 64510, 60350, 13132, 13292, 13164, 8320, 4940, 32800, 46060, 37740, 13000, 51250, 51510, 64090] (by decide +kernel)
  (forall_split (big := [20560, 23130, 49344, 12336, 64764, 15420, 52300, 51400, 12850, 65278, 13878, 61440, 65520, 4160, 57520, 61940, 57780, 12480, 49200, 62460, 49980, 61520, 64000, 65530, 60090, 64510, 60350, 4940, 13000, 51250, 51510, 64090]) (sm := [34952, 8738, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 48110, 8840, 34850, 39270, 43530, 52224, 13056, 65484, 68, 52360, 4352, 56780, 56712, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 60928, 65348, 60996, 65440, 40960, 24320, 24480, 4580, 45540, 13132, 13292, 13164, 8320, 32800, 46060, 37740]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_23_54 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [260, 13260, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [260, 13260, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [260, 13260, 160, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 43950, 8840, 34850, 4420, 48110, 39270, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 4, 52424, 256, 52684, 52680, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61940, 12480, 49200, 780, 62460, 49980, 61520, 65024, 65284, 65028, 65440, 40960, 24320, 24480, 64000, 1280, 65530, 1530, 13000, 420, 41380, 64510, 13132, 13292, 13164, 8320, 4940, 32800, 46060, 37740, 51250, 51510, 64090] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 43950, 8840, 34850, 4420, 48110, 39270, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 4, 52424, 256, 52684, 52680, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61940, 12480, 49200, 780, 62460, 49980, 61520, 65024, 65284, 65028, 65440, 40960, 24320, 24480, 64000, 1280, 65530, 1530, 13000, 420, 41380, 64510, 13132, 13292, 13164, 8320, 4940, 32800, 46060, 37740, 51250, 51510, 64090]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_23 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13260, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 43530, 49344, 64764, 15420, 52224, 65484, 52300, 52460, 52332, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 61520, 65440, 40960, 24320, 24480, 64000, 65530, 13132, 13292, 13164, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 64090] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 43530, 49344, 64764, 15420, 52224, 65484, 52300, 52460, 52332, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 61520, 65440, 40960, 24320, 24480, 64000, 65530, 13132, 13292, 13164, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 64090]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_40_23_12, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_40_23_54, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_24 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [128, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [128, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [128, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 170, 21760, 65450, 21930, 43562, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 61552, 61520, 65408, 65440, 40960, 24320, 24480, 64000, 1280, 250, 65530, 1530, 40992, 64122, 64090] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 65278, 1280]) (sm := [34952, 8738, 17476, 26214, 2570, 20560, 23130, 43520, 170, 65450, 21930, 43562, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 204, 65484, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 13878, 61440, 240, 3840, 65520, 4080, 61552, 61520, 65408, 65440, 40960, 24320, 24480, 64000, 250, 65530, 1530, 40992, 64122, 64090]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_35 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [1028, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [1028, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [1028, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44718, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 51400, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62708, 61520, 1024, 64256, 4, 65284, 64260, 65440, 40960, 24320, 24480, 64000, 1280, 65530, 1530, 1188, 42148, 64090] (by decide +kernel)
  (forall_split (big := [61166, 21760, 44718, 13056, 13260, 65278, 64256, 64260, 1280]) (sm := [34952, 8738, 17476, 26214, 2570, 20560, 23130, 43520, 65450, 21930, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 65484, 51400, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 12850, 13878, 61440, 3840, 65520, 4080, 62708, 61520, 1024, 4, 65284, 65440, 40960, 24320, 24480, 64000, 65530, 1530, 1188, 42148, 64090]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_36 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [12850, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [12850, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [12850, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 4112, 47802, 39064, 43530, 49344, 64764, 15420, 52224, 13056, 65484, 13260, 65278, 52300, 52460, 52332, 32896, 19532, 60652, 27756, 51400, 13878, 61440, 65520, 514, 62194, 49858, 61520, 12800, 52480, 50, 65330, 52530, 65440, 40960, 24320, 24480, 64000, 65530, 12818, 12978, 12946, 4626, 45746, 37522, 64090] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 65484, 13260, 65278, 52480]) (sm := [34952, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 4112, 47802, 39064, 43530, 49344, 64764, 15420, 52224, 52300, 52460, 52332, 32896, 19532, 60652, 27756, 51400, 13878, 61440, 65520, 514, 62194, 49858, 61520, 12800, 50, 65330, 52530, 65440, 40960, 24320, 24480, 64000, 65530, 12818, 12978, 12946, 4626, 45746, 37522, 64090]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_37 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [65278, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [65278, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [65278, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 21588, 65484, 65520, 3598, 65024, 256, 254, 65534, 510, 65440, 65530, 65118, 24158] (by decide +kernel)
  (forall_split (big := [65450, 21588, 65484, 65520, 3598, 65024, 256, 254, 65534, 510, 65440, 65530, 65118, 24158]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_40 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [240, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [240, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [240, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 43530, 80, 43770, 43610, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 192, 52236, 48, 52476, 52284, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61520, 65440, 40960, 24320, 24480, 64000, 1280, 250, 65530, 1530, 41200, 41040, 64010, 64090] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 65278, 1280]) (sm := [34952, 8738, 17476, 26214, 2570, 20560, 23130, 43520, 65450, 21930, 43530, 80, 43770, 43610, 49344, 3084, 12336, 64764, 15420, 52224, 65484, 192, 52236, 48, 52476, 52284, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 13878, 61440, 3840, 65520, 4080, 61520, 65440, 40960, 24320, 24480, 64000, 250, 65530, 1530, 41200, 41040, 64010, 64090]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_41 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [3840, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [3840, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [3840, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2560, 41130, 44970, 42410, 43530, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 3072, 49356, 768, 53196, 50124, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 4080, 61520, 65440, 40960, 24320, 24480, 64000, 65530, 4000, 44960, 61690, 62970, 64090] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 768, 50124, 65278]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 2560, 41130, 44970, 42410, 43530, 49344, 12336, 64764, 15420, 52224, 65484, 3072, 49356, 53196, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 61440, 65520, 4080, 61520, 65440, 40960, 24320, 24480, 64000, 65530, 4000, 44960, 61690, 62970, 64090]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_43 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [4080, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [4080, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [4080, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2720, 40970, 1360, 45050, 42330, 43530, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 3264, 49164, 816, 53244, 49980, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 61520, 65440, 40960, 24320, 24480, 64000, 65530, 3920, 45040, 44880, 2800, 61450, 62730, 64090] (by decide +kernel)
  (forall_split (big := [61166, 21760, 1360, 13056, 13260, 816, 49980, 65278]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 2720, 40970, 45050, 42330, 43530, 49344, 12336, 64764, 15420, 52224, 65484, 3264, 49164, 53244, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 61440, 65520, 61520, 65440, 40960, 24320, 24480, 64000, 65530, 3920, 45040, 44880, 2800, 61450, 62730, 64090]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_50_22 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [13260, 1280, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 1280, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 1280, 160, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 44970, 43530, 49344, 64764, 15420, 52224, 65484, 51404, 52684, 51660, 52300, 52460, 52332, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62960, 61520, 64000, 65440, 40960, 24320, 24480, 65530, 13004, 14284, 14028, 13132, 13292, 13164, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 42400, 64090] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 44970, 43530, 49344, 64764, 15420, 52224, 65484, 51404, 52684, 51660, 52300, 52460, 52332, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62960, 61520, 64000, 65440, 40960, 24320, 24480, 65530, 13004, 14284, 14028, 13132, 13292, 13164, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 42400, 64090]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_50 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [1280, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [1280, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [1280, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44970, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 1024, 51404, 256, 52684, 51660, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62960, 61520, 64000, 65440, 40960, 24320, 24480, 65530, 1530, 1440, 42400, 64090] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44970, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 1024, 51404, 256, 52684, 51660, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62960, 61520, 64000, 65440, 40960, 24320, 24480, 65530, 1530, 1440, 42400, 64090]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_40_50_22, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_51 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [250, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [250, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [250, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 80, 43770, 43600, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 200, 52228, 50, 52478, 52278, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 10, 61690, 61450, 61520, 65530, 65440, 40960, 24320, 24480, 64000, 1280, 1530, 90, 41210, 41050, 64090] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 65278, 1280]) (sm := [34952, 8738, 17476, 26214, 2570, 20560, 23130, 43520, 65450, 21930, 80, 43770, 43600, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 65484, 200, 52228, 50, 52478, 52278, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 13878, 61440, 3840, 65520, 4080, 10, 61690, 61450, 61520, 65530, 65440, 40960, 24320, 24480, 64000, 1530, 90, 41210, 41050, 64090]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40_53 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [1530, 160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [1530, 160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [1530, 160, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 1360, 45050, 44880, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 1224, 51204, 306, 52734, 51510, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 1290, 62970, 62730, 61520, 64000, 65530, 65440, 40960, 24320, 24480, 1370, 42490, 42330, 64090] (by decide +kernel)
  (forall_split (big := [61166, 26214, 21760, 1360, 13056, 13260, 306, 51510, 65278, 13878]) (sm := [34952, 8738, 17476, 2570, 20560, 23130, 43520, 65450, 21930, 45050, 44880, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 65484, 1224, 51204, 52734, 52300, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 61440, 3840, 65520, 4080, 1290, 62970, 62730, 61520, 64000, 65530, 65440, 40960, 24320, 24480, 1370, 42490, 42330, 64090]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_40 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [160, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [160, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [160, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 170, 21760, 65450, 21930, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 128, 52300, 32, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 61520, 65440, 40960, 24320, 24480, 64000, 1280, 250, 65530, 1530, 64090] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 170, 21760, 65450, 21930, 43530, 49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 128, 52300, 32, 52460, 52332, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 61520, 65440, 40960, 24320, 24480, 64000, 1280, 250, 65530, 1530, 64090]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_40_3, (by decide +kernel), MainS2_40_5, (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_40_9, MainS2_40_10, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_40_15, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_40_21, (by decide +kernel), MainS2_40_23, MainS2_40_24, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_40_35, MainS2_40_36, MainS2_40_37, (by decide +kernel), (by decide +kernel), MainS2_40_40, MainS2_40_41, (by decide +kernel), MainS2_40_43, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_40_50, MainS2_40_51, (by decide +kernel), MainS2_40_53, (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
