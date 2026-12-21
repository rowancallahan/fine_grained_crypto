module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_9_3 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [61166, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [61166, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [61166, 170, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 64764, 65484, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 61520, 61690, 61530, 60928, 4352, 238, 65518, 4590, 65440, 64000, 65530, 60996, 20046, 60138, 5140, 64080] (by decide +kernel)
  (forall_split (big := [64764, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 61520, 61690, 61530, 60138]) (sm := [65450, 65484, 60928, 4352, 238, 65518, 4590, 65440, 64000, 65530, 60996, 20046, 5140, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_5 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [2570, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [2570, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [2570, 170, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 2056, 50372, 514, 52942, 50886, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61520, 61690, 61530, 2560, 62720, 65290, 62730, 40960, 24320, 65440, 24480, 64000, 65530, 2730, 2720, 41130, 40970, 64080] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 52942, 65278, 62720]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 49344, 3084, 12336, 64764, 15420, 52224, 65484, 2056, 50372, 514, 50886, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 61440, 3840, 65520, 4080, 61520, 61690, 61530, 2560, 65290, 62730, 40960, 24320, 65440, 24480, 64000, 65530, 2730, 2720, 41130, 40970, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_9 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [21760, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [21760, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [21760, 170, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 23130, 43520, 65450, 21930, 49344, 64764, 52224, 65484, 17408, 35020, 4352, 56780, 39372, 52292, 52462, 52326, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20480, 41200, 62960, 42480, 61520, 61690, 61530, 40960, 24320, 65440, 24480, 64000, 65530, 62880, 43770, 45050, 41130, 40970, 64080] (by decide +kernel)
  (forall_split (big := [23130, 49344, 64764, 32896, 65278, 61440, 65520, 20480, 41200, 62960, 42480, 61520, 61690, 61530, 24320, 43770, 41130]) (sm := [34952, 61166, 26214, 43520, 65450, 21930, 52224, 65484, 17408, 35020, 4352, 56780, 39372, 52292, 52462, 52326, 60652, 27756, 51400, 40960, 65440, 24480, 64000, 65530, 62880, 45050, 40970, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_13 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [3084, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [3084, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [3084, 170, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2056, 41634, 44718, 42662, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61520, 61690, 61530, 3072, 62208, 12, 65292, 62220, 40960, 24320, 65440, 24480, 64000, 65530, 8, 3076, 162, 3246, 3238, 44204, 62194, 63222, 41130, 40970, 64080] (by decide +kernel)
  (forall_split (big := [61166, 21760, 44718, 13056, 13260, 65278, 62208, 62220]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 2056, 41634, 42662, 49344, 12336, 64764, 15420, 52224, 65484, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 61440, 3840, 65520, 4080, 61520, 61690, 61530, 3072, 12, 65292, 40960, 24320, 65440, 24480, 64000, 65530, 8, 3076, 162, 3246, 3238, 44204, 62194, 63222, 41130, 40970, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_19 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13056, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13056, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13056, 170, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 49344, 64764, 15420, 52224, 65484, 13260, 52292, 52462, 52326, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12288, 49392, 768, 62448, 50160, 61520, 61690, 61530, 40960, 24320, 65440, 24480, 64000, 65530, 13226, 8192, 4864, 32928, 45984, 37792, 12800, 256, 51450, 64506, 51706, 41130, 40970, 64080] (by decide +kernel)
  (forall_split (big := [20560, 23130, 49344, 64764, 15420, 32896, 61440, 65520, 12288, 49392, 768, 62448, 50160, 61520, 61690, 61530, 256, 41130]) (sm := [34952, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 52224, 65484, 13260, 52292, 52462, 52326, 19532, 60652, 27756, 51400, 65278, 13878, 40960, 24320, 65440, 24480, 64000, 65530, 13226, 8192, 4864, 32928, 45984, 37792, 12800, 51450, 64506, 51706, 40970, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_21_55 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [260, 13260, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [260, 13260, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [260, 13260, 170, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 43950, 8840, 34850, 4420, 48110, 39270, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 4, 52424, 256, 52684, 52680, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61940, 12480, 49200, 780, 62460, 49980, 61520, 61690, 61530, 65024, 65284, 65028, 40960, 24320, 65440, 24480, 64000, 1280, 65530, 1530, 13000, 430, 41380, 64510, 13124, 13294, 13158, 8320, 4940, 32800, 46060, 37740, 51250, 51510, 41130, 40970, 64080] (by decide +kernel)
  (forall_split (big := [2570, 20560, 23130, 4420, 49344, 3084, 12336, 64764, 15420, 52684, 32896, 19532, 8224, 60652, 27756, 61440, 3840, 65520, 4080, 61940, 12480, 49200, 780, 62460, 49980, 61520, 61690, 61530, 65024, 40960, 24320, 65440, 24480, 41380, 8320, 4940, 32800, 46060, 37740, 41130, 40970]) (sm := [34952, 8738, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 43950, 8840, 34850, 48110, 39270, 52224, 13056, 65484, 4, 52424, 256, 52680, 52292, 52462, 52326, 51400, 1028, 12850, 65278, 13878, 65284, 65028, 64000, 1280, 65530, 1530, 13000, 430, 64510, 13124, 13294, 13158, 51250, 51510, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_21 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13260, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 170, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 49344, 64764, 15420, 52224, 65484, 52292, 52462, 52326, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 61520, 61690, 61530, 40960, 24320, 65440, 24480, 64000, 65530, 13124, 13294, 13158, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 41130, 40970, 64080] (by decide +kernel)
  (forall_split (big := [61166, 20560, 23130, 21760, 4420, 49344, 64764, 15420, 32896, 19532, 60652, 27756, 65278, 61440, 65520, 12480, 49200, 780, 62460, 49980, 61520, 61690, 61530, 40960, 24320, 65440, 24480, 8320, 4940, 32800, 46060, 37740, 260, 41130, 40970]) (sm := [34952, 17476, 26214, 43520, 65450, 21930, 8840, 34850, 48110, 39270, 52224, 65484, 52292, 52462, 52326, 51400, 13878, 64000, 65530, 13124, 13294, 13158, 13000, 51250, 64510, 51510, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_9_21_55, (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_38 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [240, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [240, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [240, 170, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 43530, 80, 43770, 43610, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 192, 52236, 48, 52476, 52284, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61520, 61690, 61530, 40960, 24320, 65440, 24480, 64000, 1280, 250, 65530, 1530, 90, 41200, 41040, 64010, 41130, 40970, 64080] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 65278, 1280]) (sm := [34952, 8738, 17476, 26214, 2570, 20560, 23130, 43520, 65450, 21930, 43530, 80, 43770, 43610, 49344, 3084, 12336, 64764, 15420, 52224, 65484, 192, 52236, 48, 52476, 52284, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 13878, 61440, 3840, 65520, 4080, 61520, 61690, 61530, 40960, 24320, 65440, 24480, 64000, 250, 65530, 1530, 90, 41200, 41040, 64010, 41130, 40970, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_39 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [3840, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [3840, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [3840, 170, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2560, 41130, 44970, 42410, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 3072, 49356, 768, 53196, 50124, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 4080, 61520, 61690, 61530, 40960, 24320, 65440, 24480, 64000, 65530, 4010, 44960, 62970, 40970, 64080] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 768, 50124, 65278]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 2560, 41130, 44970, 42410, 49344, 12336, 64764, 15420, 52224, 65484, 3072, 49356, 53196, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 61440, 65520, 4080, 61520, 61690, 61530, 40960, 24320, 65440, 24480, 64000, 65530, 4010, 44960, 62970, 40970, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_41 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [4080, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [4080, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [4080, 170, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2720, 40970, 1360, 45050, 42330, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 3264, 49164, 816, 53244, 49980, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 61520, 61690, 61530, 40960, 24320, 65440, 24480, 64000, 65530, 3920, 4090, 3930, 45040, 44880, 2800, 61450, 62730, 41130, 64080] (by decide +kernel)
  (forall_split (big := [61166, 21760, 1360, 13056, 13260, 816, 49980, 65278]) (sm := [34952, 8738, 17476, 26214, 20560, 23130, 43520, 65450, 21930, 2720, 40970, 45050, 42330, 49344, 12336, 64764, 15420, 52224, 65484, 3264, 49164, 53244, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 13878, 61440, 65520, 61520, 61690, 61530, 40960, 24320, 65440, 24480, 64000, 65530, 3920, 4090, 3930, 45040, 44880, 2800, 61450, 62730, 41130, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_43 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [10, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [10, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [10, 170, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 43680, 49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 8, 52420, 2, 52430, 52422, 136, 52292, 34, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 61690, 160, 61520, 61530, 65290, 40960, 24320, 65440, 24480, 64000, 1280, 250, 65530, 1530, 41130, 64240, 40970, 64080] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 65278, 1280]) (sm := [34952, 8738, 17476, 26214, 2570, 20560, 23130, 43520, 65450, 21930, 43680, 49344, 3084, 12336, 64764, 15420, 52224, 204, 65484, 8, 52420, 2, 52430, 52422, 136, 52292, 34, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 13878, 61440, 240, 3840, 65520, 4080, 61690, 160, 61520, 61530, 65290, 40960, 24320, 65440, 24480, 64000, 250, 65530, 1530, 41130, 64240, 40970, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_51_21 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [13260, 1280, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 1280, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 1280, 170, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 44970, 49344, 64764, 15420, 52224, 65484, 51404, 52684, 51660, 52292, 52462, 52326, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62960, 61520, 61690, 61530, 64000, 40960, 24320, 65440, 24480, 65530, 13004, 14284, 14028, 13124, 13294, 13158, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 42400, 41130, 40970, 64080] (by decide +kernel)
  (forall_split (big := [20560, 23130, 21760, 49344, 64764, 15420, 52684, 32896, 19532, 60652, 27756, 61440, 65520, 12480, 49200, 780, 62460, 49980, 62960, 61520, 61690, 61530, 40960, 24320, 65440, 24480, 8320, 4940, 32800, 46060, 37740, 42400, 41130, 40970]) (sm := [34952, 17476, 61166, 26214, 43520, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 44970, 52224, 65484, 51404, 51660, 52292, 52462, 52326, 51400, 65278, 13878, 64000, 65530, 13004, 14284, 14028, 13124, 13294, 13158, 13000, 260, 51250, 64510, 51510, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_51 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [1280, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [1280, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [1280, 170, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 44970, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 1024, 51404, 256, 52684, 51660, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62960, 61520, 61690, 61530, 64000, 40960, 24320, 65440, 24480, 65530, 1530, 1450, 42400, 41130, 40970, 64080] (by decide +kernel)
  (forall_split (big := [61166, 2570, 20560, 23130, 21760, 49344, 3084, 12336, 64764, 15420, 13260, 256, 52684, 32896, 19532, 8224, 60652, 27756, 65278, 61440, 3840, 65520, 4080, 62960, 61520, 61690, 61530, 40960, 24320, 65440, 24480, 42400, 41130, 40970]) (sm := [34952, 8738, 17476, 26214, 43520, 65450, 21930, 44970, 52224, 13056, 65484, 1024, 51404, 51660, 52292, 52462, 52326, 51400, 12850, 13878, 64000, 65530, 1530, 1450, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_9_51_21, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9_52 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [250, 170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [250, 170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [250, 170, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 80, 43770, 43600, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 200, 52228, 50, 52478, 52278, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61690, 61450, 61520, 61530, 65530, 40960, 24320, 65440, 24480, 64000, 1280, 1530, 90, 41210, 41050, 41130, 40970, 64080] (by decide +kernel)
  (forall_split (big := [61166, 21760, 13056, 13260, 65278, 1280]) (sm := [34952, 8738, 17476, 26214, 2570, 20560, 23130, 43520, 65450, 21930, 80, 43770, 43600, 49344, 3084, 12336, 64764, 15420, 52224, 65484, 200, 52228, 50, 52478, 52278, 52292, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 13878, 61440, 3840, 65520, 4080, 61690, 61450, 61520, 61530, 65530, 40960, 24320, 65440, 24480, 64000, 1530, 90, 41210, 41050, 41130, 40970, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_9 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [170, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [170, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [170, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 136, 52292, 34, 52462, 52326, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 240, 3840, 65520, 4080, 61520, 10, 61690, 61530, 40960, 24320, 65440, 24480, 64000, 1280, 250, 65530, 1530, 41130, 40970, 64080] (by decide +kernel)
  (forall_split (big := [61166, 2570, 20560, 23130, 21760, 49344, 3084, 12336, 64764, 15420, 13056, 13260, 32896, 19532, 8224, 60652, 27756, 65278, 61440, 240, 3840, 65520, 4080, 61520, 10, 61690, 61530, 40960, 24320, 65440, 24480, 1280, 250, 41130, 40970]) (sm := [34952, 8738, 17476, 26214, 43520, 65450, 21930, 52224, 204, 65484, 136, 52292, 34, 52462, 52326, 51400, 1028, 12850, 13878, 64000, 65530, 1530, 64080]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [MainS2_9_3, MainS2_9_5, (by decide +kernel), (by decide +kernel), MainS2_9_9, (by decide +kernel), MainS2_9_13, (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_9_19, MainS2_9_21, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_9_38, MainS2_9_39, (by decide +kernel), MainS2_9_41, (by decide +kernel), MainS2_9_43, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_9_51, MainS2_9_52, (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
