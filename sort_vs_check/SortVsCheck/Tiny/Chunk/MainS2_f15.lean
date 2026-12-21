module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_22_0 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [34952, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [34952, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [34952, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 48110, 39270, 49344, 64764, 52224, 65484, 60652, 51400, 65278, 61440, 65520, 28784, 2056, 63736, 30840, 49200, 62460, 49980, 34816, 30464, 136, 65416, 30600, 40960, 65440, 64000, 65530, 13124, 48076, 47940, 43176, 10280, 29298, 46060, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [61166, 49344, 64764, 60652, 51400, 65278, 61440, 65520, 28784, 2056, 63736, 30840, 49200, 62460, 49980, 40960, 65440, 43176, 10280, 46060, 37740]) (sm := [43520, 65450, 48110, 39270, 52224, 65484, 34816, 30464, 136, 65416, 30600, 64000, 65530, 13124, 48076, 47940, 29298, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_1 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [17476, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [17476, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [17476, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 61440, 65520, 16448, 45232, 62708, 46260, 49200, 62460, 49980, 17408, 47872, 68, 65348, 47940, 40960, 24320, 65440, 24480, 64000, 65530, 13192, 30668, 30600, 58596, 47802, 48830, 32800, 46060, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [20560, 23130, 49344, 64764, 32896, 19532, 65278, 61440, 65520, 16448, 45232, 62708, 46260, 49200, 62460, 49980, 47802, 48830]) (sm := [34952, 61166, 26214, 43520, 21760, 65450, 21930, 34850, 48110, 39270, 52224, 65484, 60652, 27756, 51400, 17408, 47872, 68, 65348, 47940, 40960, 24320, 65440, 24480, 64000, 65530, 13192, 30668, 30600, 58596, 32800, 46060, 37740, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_2 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [61166, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [61166, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [61166, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 64764, 65484, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 62460, 60928, 4352, 238, 65518, 4590, 65440, 64000, 65530, 8908, 52258, 56610, 20046, 60138, 5140, 64510] (by decide +kernel)
  (forall_split (big := [64764, 65278, 61440, 65520, 57568, 4112, 3598, 7710, 62460, 64000, 65530, 60138, 5140, 64510]) (sm := [65450, 65484, 60928, 4352, 238, 65518, 4590, 65440, 8908, 52258, 56610, 20046]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_3 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [26214, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [26214, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [26214, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 43520, 65450, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 24672, 37008, 1542, 63222, 38550, 49200, 62460, 49980, 26112, 39168, 102, 65382, 40960, 65440, 64000, 65530, 8772, 17442, 4488, 30702, 17990, 59110, 50886, 25186, 39064, 40092, 32800, 46060, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [49344, 64764, 32896, 27756, 65278, 61440, 65520, 24672, 37008, 1542, 63222, 38550, 49200, 62460, 49980, 4488, 50886, 40092]) (sm := [34952, 61166, 43520, 65450, 34850, 48110, 39270, 52224, 65484, 60652, 51400, 26112, 39168, 102, 65382, 40960, 65440, 64000, 65530, 8772, 17442, 30702, 17990, 59110, 25186, 39064, 32800, 46060, 37740, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_4 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [20560, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [20560, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [20560, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 23130, 43520, 21760, 65450, 21930, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 16448, 35980, 4112, 56540, 40092, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 49200, 62460, 49980, 20480, 44800, 80, 65360, 44880, 40960, 24320, 65440, 24480, 64000, 65530, 4160, 16400, 9100, 29660, 25500, 32800, 46060, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 61166, 26214, 23130, 43520, 21760, 65450, 21930, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 16448, 35980, 4112, 56540, 40092, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 49200, 62460, 49980, 20480, 44800, 80, 65360, 44880, 40960, 24320, 65440, 24480, 64000, 65530, 4160, 16400, 9100, 29660, 25500, 32800, 46060, 37740, 51250, 64510, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_5_40 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [8580, 23130, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [8580, 23130, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [8580, 23130, 13260, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 43520, 21760, 65450, 21930, 35370, 43950, 35630, 8840, 34850, 48110, 39270, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 132, 52296, 8448, 60876, 60744, 18504, 33924, 57054, 38550, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 61940, 53620, 12480, 49200, 62460, 49980, 56832, 65412, 56964, 23040, 42240, 65370, 42330, 40960, 24320, 65440, 24480, 64000, 65530, 31710, 32800, 41380, 33060, 55930, 64510, 56190, 18450, 27030, 46060, 37740, 13000, 51250, 51510] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 20560, 43520, 21760, 65450, 21930, 35370, 43950, 35630, 8840, 34850, 48110, 39270, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 132, 52296, 8448, 60876, 60744, 18504, 33924, 57054, 38550, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 61940, 53620, 12480, 49200, 62460, 49980, 56832, 65412, 56964, 23040, 42240, 65370, 42330, 40960, 24320, 65440, 24480, 64000, 65530, 31710, 32800, 41380, 33060, 55930, 64510, 56190, 18450, 27030, 46060, 37740, 13000, 51250, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_5 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [23130, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [23130, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [23130, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 43520, 65450, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 18504, 33924, 4626, 57054, 38550, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 49200, 62460, 49980, 23040, 42240, 90, 65370, 42330, 40960, 24320, 65440, 24480, 64000, 65530, 4680, 18450, 8580, 31710, 27030, 32800, 46060, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 61166, 26214, 43520, 65450, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 18504, 33924, 4626, 57054, 38550, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 49200, 62460, 49980, 23040, 42240, 90, 65370, 42330, 40960, 24320, 65440, 24480, 64000, 65530, 4680, 18450, 8580, 31710, 27030, 32800, 46060, 37740, 51250, 64510, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_22_5_40, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_6 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [43520, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [43520, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [43520, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 48110, 49344, 64764, 52224, 65484, 34816, 17612, 8704, 61132, 26316, 60652, 51400, 65278, 61440, 65520, 20720, 2560, 64240, 23280, 49200, 62460, 49980, 65440, 64000, 65530, 4556, 48076, 39372, 43680, 2720, 20730, 46060, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [49344, 64764, 65278, 61440, 65520, 20720, 2560, 64240, 23280, 49200, 62460, 49980, 64000, 43680, 2720]) (sm := [61166, 65450, 48110, 52224, 65484, 34816, 17612, 8704, 61132, 26316, 60652, 51400, 65440, 65530, 4556, 48076, 39372, 20730, 46060, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_7 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [21760, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [21760, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [21760, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 23130, 43520, 65450, 21930, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 17408, 35020, 4352, 56780, 39372, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20480, 41200, 62960, 42480, 49200, 62460, 49980, 40960, 24320, 65440, 24480, 64000, 65530, 8908, 30668, 26316, 62880, 43770, 45050, 32800, 46060, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 23130, 49344, 64764, 32896, 51400, 65278, 61440, 65520, 20480, 41200, 62960, 42480, 49200, 62460, 49980, 24320, 64000, 65530, 43770, 45050, 51250, 64510, 51510]) (sm := [61166, 26214, 43520, 65450, 21930, 34850, 48110, 39270, 52224, 65484, 17408, 35020, 4352, 56780, 39372, 60652, 27756, 40960, 65440, 24480, 8908, 30668, 26316, 62880, 32800, 46060, 37740]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_8 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [65450, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [65450, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [65450, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65484, 52360, 68, 13090, 65518, 13158, 65520, 61600, 80, 3850, 65530, 3930, 13192, 52258, 52326, 24330, 64170, 1360] (by decide +kernel)
  (forall_split (big := [65520, 61600, 80, 3850, 65530, 3930, 64170, 1360]) (sm := [65484, 52360, 68, 13090, 65518, 13158, 13192, 52258, 52326, 24330]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_9 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [21930, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [21930, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [21930, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 23130, 43520, 65450, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 17544, 34884, 4386, 56814, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20640, 41040, 1290, 62970, 42330, 49200, 62460, 49980, 40960, 24320, 65440, 24480, 64000, 65530, 4488, 17442, 8772, 30702, 21770, 62890, 62730, 20650, 43600, 44880, 32800, 46060, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [23130, 49344, 64764, 32896, 65278, 61440, 65520, 20640, 41040, 1290, 62970, 42330, 49200, 62460, 49980, 24480, 4488, 62730, 44880]) (sm := [34952, 61166, 26214, 43520, 65450, 34850, 48110, 39270, 52224, 65484, 17544, 34884, 4386, 56814, 60652, 27756, 51400, 40960, 24320, 65440, 64000, 65530, 17442, 8772, 30702, 21770, 62890, 20650, 43600, 32800, 46060, 37740, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_10 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [8840, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [8840, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [8840, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 34850, 48110, 39270, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 136, 52292, 8704, 61132, 60996, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 520, 62200, 53880, 12480, 49200, 62460, 49980, 56576, 65416, 56712, 40960, 24320, 65440, 24480, 64000, 65530, 32800, 41640, 33320, 55410, 46060, 37740, 13000, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [61166, 20560, 23130, 21760, 49344, 12336, 64764, 15420, 61132, 60996, 32896, 19532, 60652, 27756, 65278, 61440, 65520, 53360, 520, 62200, 53880, 12480, 49200, 62460, 49980, 56576, 56712, 40960, 24320, 65440, 24480, 32800, 41640, 33320, 46060, 37740, 13000]) (sm := [34952, 17476, 26214, 43520, 65450, 21930, 34850, 48110, 39270, 52224, 13056, 65484, 136, 52292, 8704, 51400, 12850, 13878, 65416, 64000, 65530, 55410, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_11 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [34850, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [34850, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [34850, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 43520, 65450, 48110, 39270, 49344, 64764, 52224, 65484, 34816, 17612, 34, 52462, 17646, 60652, 51400, 65278, 61440, 65520, 28880, 2050, 63730, 30930, 49200, 62460, 49980, 30464, 65314, 30498, 40960, 65440, 64000, 65530, 43170, 10370, 29400, 46060, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [49344, 64764, 65278, 61440, 65520, 28880, 2050, 63730, 30930, 49200, 62460, 49980, 43170, 10370, 51250]) (sm := [34952, 61166, 43520, 65450, 48110, 39270, 52224, 65484, 34816, 17612, 34, 52462, 17646, 60652, 51400, 30464, 65314, 30498, 40960, 65440, 64000, 65530, 29400, 46060, 37740, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_12_59 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [8320, 4420, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [8320, 4420, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [8320, 4420, 13260, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35370, 48110, 8840, 34850, 39270, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 128, 52300, 8192, 60620, 60492, 52360, 56780, 56712, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 57520, 61940, 57780, 12480, 49200, 62460, 49980, 57088, 65408, 57216, 60928, 65348, 60996, 40960, 24320, 65440, 24480, 64000, 65530, 12740, 32800, 55930, 45540, 60090, 64510, 60350, 46060, 37740, 13000, 51250, 51510] (by decide +kernel)
  (forall_split (big := [20560, 23130, 8840, 49344, 12336, 64764, 15420, 52300, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 57520, 61940, 57780, 12480, 49200, 62460, 49980, 65408, 64000, 65530, 12740, 55930, 60090, 64510, 60350, 13000, 51250, 51510]) (sm := [34952, 8738, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 35370, 48110, 34850, 39270, 52224, 13056, 65484, 128, 8192, 60620, 60492, 52360, 56780, 56712, 32896, 19532, 60652, 27756, 57088, 57216, 60928, 65348, 60996, 40960, 24320, 65440, 24480, 32800, 45540, 46060, 37740]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_12 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [4420, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [4420, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [4420, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 48110, 8840, 34850, 39270, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 68, 52360, 4352, 56780, 56712, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 4160, 57520, 61940, 57780, 12480, 49200, 62460, 49980, 60928, 65348, 60996, 40960, 24320, 65440, 24480, 64000, 65530, 45540, 60090, 64510, 60350, 8320, 4940, 32800, 46060, 37740, 13000, 51250, 51510] (by decide +kernel)
  (forall_split (big := [34952, 20560, 23130, 8840, 49344, 12336, 64764, 15420, 52360, 56712, 32896, 51400, 12850, 65278, 13878, 61440, 65520, 4160, 57520, 61940, 57780, 12480, 49200, 62460, 49980, 65348, 60996, 64000, 65530, 60090, 64510, 60350, 8320, 4940, 13000, 51250, 51510]) (sm := [8738, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 48110, 34850, 39270, 52224, 13056, 65484, 68, 4352, 56780, 19532, 8224, 60652, 27756, 60928, 40960, 24320, 65440, 24480, 45540, 32800, 46060, 37740]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_22_12_59, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_13 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [48110, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [48110, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [48110, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 49344, 64764, 52224, 65484, 35020, 17408, 13090, 65518, 30498, 60652, 51400, 65278, 61440, 65520, 45280, 16400, 2830, 64510, 19230, 49200, 62460, 49980, 47872, 238, 17646, 65440, 64000, 65530, 6990, 47850, 16660, 51250, 51510] (by decide +kernel)
  (forall_split (big := [49344, 64764, 65278, 61440, 65520, 45280, 16400, 2830, 64510, 19230, 49200, 62460, 49980, 47850, 16660]) (sm := [61166, 65450, 52224, 65484, 35020, 17408, 13090, 65518, 30498, 60652, 51400, 47872, 238, 17646, 65440, 64000, 65530, 6990, 51250, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_14 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [39270, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [39270, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [39270, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 48110, 49344, 64764, 52224, 65484, 34884, 17544, 4386, 56814, 60652, 51400, 65278, 61440, 65520, 36960, 24720, 2310, 63990, 27030, 49200, 62460, 49980, 39168, 26112, 102, 65382, 40960, 65440, 64000, 65530, 6470, 47590, 14790, 39010, 25240, 64510, 25500, 46060, 51250, 51510] (by decide +kernel)
  (forall_split (big := [49344, 64764, 65278, 61440, 65520, 36960, 24720, 2310, 63990, 27030, 49200, 62460, 49980, 14790, 25500, 51510]) (sm := [61166, 43520, 65450, 48110, 52224, 65484, 34884, 17544, 4386, 56814, 60652, 51400, 39168, 26112, 102, 65382, 40960, 65440, 64000, 65530, 6470, 47590, 39010, 25240, 64510, 46060, 51250]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_15 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [49344, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [49344, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [49344, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 10794, 16448, 60138, 27242, 64764, 52224, 65484, 60652, 51400, 65278, 61440, 65520, 62460, 49980, 49152, 16128, 192, 65472, 16320, 65440, 64000, 65530, 13068, 62412, 62220, 57568, 24672, 14906, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [61166, 65450, 10794, 16448, 60138, 27242, 64764, 52224, 65484, 60652, 51400, 65278, 61440, 65520, 62460, 49980, 49152, 16128, 192, 65472, 16320, 65440, 64000, 65530, 13068, 62412, 62220, 57568, 24672, 14906, 51250, 64510, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_16 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [64764, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [64764, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [64764, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 43176, 514, 21588, 65278, 22102, 65484, 65520, 64512, 768, 252, 65532, 1020, 65440, 65530, 12492, 52272, 53040, 23644, 63736, 1542] (by decide +kernel)
  (forall_split (big := [65450, 43176, 514, 21588, 65278, 22102, 65484, 65520, 64512, 768, 252, 65532, 1020, 65440, 65530, 12492, 52272, 53040, 23644, 63736, 1542]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_17 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [15420, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [15420, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [15420, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 10280, 33410, 5140, 48830, 38550, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 61440, 65520, 49200, 62460, 49980, 15360, 49920, 60, 65340, 40960, 24320, 65440, 24480, 64000, 65530, 12300, 3120, 960, 16380, 7196, 48316, 40092, 14392, 49858, 50886, 32800, 46060, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 10280, 33410, 5140, 48830, 38550, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 61440, 65520, 49200, 62460, 49980, 15360, 49920, 60, 65340, 40960, 24320, 65440, 24480, 64000, 65530, 12300, 3120, 960, 16380, 7196, 48316, 40092, 14392, 49858, 50886, 32800, 46060, 37740, 51250, 64510, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_18 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [52224, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [52224, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [52224, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 34816, 8874, 17408, 61098, 26282, 64764, 65484, 60652, 65278, 61440, 65520, 49152, 12528, 3072, 64752, 15600, 62460, 65440, 64000, 65530, 32768, 19456, 8352, 60576, 27808, 51200, 1024, 13050, 65274, 14074, 64510] (by decide +kernel)
  (forall_split (big := [64764, 65278, 61440, 65520, 49152, 12528, 3072, 64752, 15600, 62460, 64000, 8352, 65274]) (sm := [61166, 65450, 34816, 8874, 17408, 61098, 26282, 65484, 60652, 65440, 65530, 32768, 19456, 60576, 27808, 51200, 1024, 13050, 14074, 64510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_19 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [65484, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [65484, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [65484, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [43656, 34, 21828, 65518, 21862, 65520, 61632, 48, 3852, 65532, 3900, 65530, 41088, 24396, 32, 65516, 24428, 64200, 1284, 50, 65534, 1334] (by decide +kernel)
  (forall_split (big := [65520, 61632, 48, 3852, 65532, 3900, 41088, 1284]) (sm := [43656, 34, 21828, 65518, 21862, 65530, 24396, 32, 65516, 24428, 64200, 50, 65534, 1334]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_20 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [32896, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [32896, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [32896, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 43520, 65450, 10794, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 60652, 51400, 65278, 61440, 65520, 28784, 49200, 62460, 49980, 32768, 32512, 128, 65408, 32640, 40960, 65440, 64000, 65530, 13132, 46028, 45900, 31354, 46060, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 61166, 43520, 65450, 10794, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 60652, 51400, 65278, 61440, 65520, 28784, 49200, 62460, 49980, 32768, 32512, 128, 65408, 32640, 40960, 65440, 64000, 65530, 13132, 46028, 45900, 31354, 46060, 37740, 51250, 64510, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_21 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [19532, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [19532, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [19532, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 2056, 41634, 59110, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 16448, 45232, 48316, 49200, 62460, 49980, 19456, 45824, 76, 65356, 45900, 40960, 24320, 65440, 24480, 64000, 65530, 13184, 32716, 32640, 18504, 45746, 46774, 32800, 46060, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 20560, 23130, 2056, 41634, 49344, 64764, 52224, 32896, 51400, 65278, 61440, 65520, 16448, 45232, 48316, 49200, 62460, 49980, 65356, 64000, 65530, 13184, 32640, 18504, 45746, 46774, 51250, 64510, 51510]) (sm := [61166, 26214, 43520, 21760, 65450, 21930, 59110, 34850, 48110, 39270, 65484, 60652, 27756, 19456, 45824, 76, 45900, 40960, 24320, 65440, 24480, 32716, 32800, 46060, 37740]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_22 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [60652, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [60652, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [60652, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 43176, 514, 17990, 64764, 65484, 65278, 61440, 65520, 57568, 4112, 7196, 62460, 60416, 4864, 236, 65516, 5100, 65440, 64000, 65530, 8396, 52256, 57120, 59624, 4626, 5654, 64510] (by decide +kernel)
  (forall_split (big := [61166, 43176, 514, 64764, 65278, 61440, 65520, 57568, 4112, 7196, 62460, 64000, 65530, 59624, 4626, 5654, 64510]) (sm := [65450, 17990, 65484, 60416, 4864, 236, 65516, 5100, 65440, 8396, 52256, 57120]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_23 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [27756, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [27756, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [27756, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 43520, 65450, 10280, 33410, 50886, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 32896, 60652, 51400, 65278, 61440, 65520, 24672, 37008, 40092, 49200, 62460, 49980, 27648, 37632, 108, 65388, 37740, 40960, 65440, 64000, 65530, 8268, 19488, 4992, 32748, 26728, 37522, 38550, 32800, 46060, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 33410, 50886, 49344, 64764, 32896, 51400, 65278, 61440, 65520, 24672, 37008, 40092, 49200, 62460, 49980, 65388, 64000, 65530, 4992, 26728, 37522, 38550, 51250, 64510, 51510]) (sm := [61166, 43520, 65450, 10280, 34850, 48110, 39270, 52224, 65484, 60652, 27648, 37632, 108, 37740, 40960, 65440, 8268, 19488, 32748, 32800, 46060]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_24 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [51400, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [51400, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [51400, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 16448, 60138, 25186, 64764, 52224, 65484, 60652, 65278, 61440, 65520, 2056, 63736, 14392, 62460, 51200, 14080, 200, 65480, 14280, 65440, 64000, 65530, 13060, 64460, 64260, 18504, 59624, 26728, 64510, 51510] (by decide +kernel)
  (forall_split (big := [61166, 16448, 60138, 64764, 60652, 65278, 61440, 65520, 2056, 63736, 14392, 62460, 65440, 18504, 59624, 26728]) (sm := [65450, 25186, 52224, 65484, 51200, 14080, 200, 65480, 14280, 64000, 65530, 13060, 64460, 64260, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_25 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [65278, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [65278, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [65278, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 21588, 65484, 65520, 3598, 65024, 256, 254, 65534, 510, 65440, 65530, 13004, 52274, 52530, 24158] (by decide +kernel)
  (forall_split (big := [65450, 21588, 65484, 65520, 3598, 65024, 256, 254, 65534, 510, 65440, 65530, 13004, 52274, 52530, 24158]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_26 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13878, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13878, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13878, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 5140, 48830, 40092, 34850, 48110, 39270, 49344, 64764, 15420, 52224, 65484, 51400, 65278, 32896, 19532, 60652, 27756, 61440, 65520, 1542, 63222, 50886, 49200, 62460, 49980, 13824, 51456, 54, 65334, 51510, 40960, 24320, 65440, 24480, 64000, 65530, 12804, 1074, 456, 14334, 5654, 46774, 38550, 32800, 46060, 37740, 51250, 64510] (by decide +kernel)
  (forall_split (big := [61166, 26214, 20560, 23130, 21760, 48830, 40092, 49344, 64764, 15420, 65278, 32896, 19532, 60652, 27756, 61440, 65520, 1542, 63222, 50886, 49200, 62460, 49980, 51456, 40960, 24320, 65440, 24480, 456, 5654, 46774, 38550, 32800, 46060, 37740]) (sm := [34952, 17476, 43520, 65450, 21930, 5140, 34850, 48110, 39270, 52224, 65484, 51400, 13824, 54, 65334, 51510, 64000, 65530, 12804, 1074, 14334, 51250, 64510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_27 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [61440, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [61440, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [61440, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 2730, 20480, 64170, 23210, 64764, 65484, 49152, 3276, 12288, 64716, 15564, 65278, 65520, 62460, 65440, 64000, 65530, 972, 62412, 50124, 61600, 20640, 2810, 64510] (by decide +kernel)
  (forall_split (big := [65450, 2730, 20480, 64170, 23210, 64764, 65484, 49152, 3276, 12288, 64716, 15564, 65278, 65520, 62460, 65440, 64000, 65530, 972, 62412, 50124, 61600, 20640, 2810, 64510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_28 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [65520, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [65520, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [65520, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [43680, 10, 21840, 65530, 21850, 52416, 12, 13104, 65532, 13116, 13248, 52272, 52284, 24400, 64240, 1290] (by decide +kernel)
  (forall_split (big := [43680, 10, 21840, 65530, 21850, 52416, 12, 13104, 65532, 13116, 13248, 52272, 52284, 24400, 64240, 1290]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_29 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [12480, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [12480, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [12480, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35370, 4160, 47850, 39530, 34850, 48110, 39270, 49344, 64764, 15420, 52224, 13056, 65484, 192, 52236, 12288, 64716, 64524, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 49200, 62460, 49980, 52992, 65472, 53184, 40960, 24320, 65440, 24480, 64000, 65530, 32800, 45280, 36960, 51770, 46060, 37740, 13000, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35370, 4160, 47850, 39530, 34850, 48110, 39270, 49344, 64764, 15420, 52224, 13056, 65484, 192, 52236, 12288, 64716, 64524, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 49200, 62460, 49980, 52992, 65472, 53184, 40960, 24320, 65440, 24480, 64000, 65530, 32800, 45280, 36960, 51770, 46060, 37740, 13000, 51250, 64510, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_30 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [49200, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [49200, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [49200, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 10890, 16400, 60090, 27290, 49344, 64764, 52224, 65484, 49152, 3276, 48, 52476, 3324, 60652, 51400, 65278, 61440, 65520, 62460, 49980, 16128, 65328, 16176, 65440, 64000, 65530, 57520, 24720, 15050, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [61166, 65450, 10890, 16400, 60090, 27290, 49344, 64764, 52224, 65484, 49152, 3276, 48, 52476, 3324, 60652, 51400, 65278, 61440, 65520, 62460, 49980, 16128, 65328, 16176, 65440, 64000, 65530, 57520, 24720, 15050, 51250, 64510, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_31 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [780, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [780, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [780, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 520, 43170, 43950, 43430, 8840, 34850, 4420, 48110, 39270, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 12, 52416, 768, 53196, 53184, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62460, 12480, 49200, 49980, 64512, 65292, 64524, 40960, 24320, 65440, 24480, 64000, 1280, 65530, 1530, 41900, 63730, 64510, 63990, 8320, 4940, 32800, 46060, 37740, 13000, 51250, 51510] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 520, 43170, 43950, 43430, 8840, 34850, 4420, 48110, 39270, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 12, 52416, 768, 53196, 53184, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 62460, 12480, 49200, 49980, 64512, 65292, 64524, 40960, 24320, 65440, 24480, 64000, 1280, 65530, 1530, 41900, 63730, 64510, 63990, 8320, 4940, 32800, 46060, 37740, 13000, 51250, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_32 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [62460, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [62460, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [62460, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 41640, 2050, 20820, 64510, 22870, 64764, 65484, 49356, 3072, 13104, 65532, 16176, 65278, 65520, 62208, 252, 3324, 65440, 64000, 65530, 21340, 62200, 2310] (by decide +kernel)
  (forall_split (big := [65450, 41640, 2050, 20820, 64510, 22870, 64764, 65484, 49356, 3072, 13104, 65532, 16176, 65278, 65520, 62208, 252, 3324, 65440, 64000, 65530, 21340, 62200, 2310]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_33 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [49980, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [49980, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [49980, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 33320, 10370, 16660, 60350, 27030, 64764, 52224, 65484, 49164, 3264, 816, 53244, 60652, 51400, 65278, 61440, 65520, 62460, 49920, 15360, 60, 65340, 65440, 64000, 65530, 17180, 58300, 25500, 49720, 14530, 64510, 14790, 51250, 51510] (by decide +kernel)
  (forall_split (big := [61166, 65450, 33320, 10370, 16660, 60350, 27030, 64764, 52224, 65484, 49164, 3264, 816, 53244, 60652, 51400, 65278, 61440, 65520, 62460, 49920, 15360, 60, 65340, 65440, 64000, 65530, 17180, 58300, 25500, 49720, 14530, 64510, 14790, 51250, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_34 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [40960, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [40960, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [40960, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 2730, 48110, 49344, 64764, 52224, 65484, 32768, 19660, 8192, 60620, 27852, 60652, 51400, 65278, 61440, 65520, 20720, 49200, 62460, 49980, 65440, 64000, 65530, 5068, 46028, 37836, 23290, 46060, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [43520, 2730, 49344, 64764, 51400, 65278, 61440, 65520, 20720, 49200, 62460, 49980, 64000, 65530, 23290, 51250, 64510, 51510]) (sm := [61166, 65450, 48110, 52224, 65484, 32768, 19660, 8192, 60620, 27852, 60652, 65440, 5068, 46028, 37836, 46060]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_35 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [24320, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [24320, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [24320, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 43520, 65450, 2560, 41130, 62890, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 19456, 32972, 4864, 57292, 37836, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20480, 41200, 45040, 49200, 62460, 49980, 40960, 65440, 24480, 64000, 65530, 8396, 32716, 27852, 23040, 41210, 42490, 32800, 46060, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 2560, 41130, 49344, 64764, 32896, 51400, 65278, 61440, 65520, 20480, 41200, 45040, 49200, 62460, 49980, 64000, 65530, 23040, 41210, 42490, 51250, 64510, 51510]) (sm := [61166, 26214, 43520, 65450, 62890, 34850, 48110, 39270, 52224, 65484, 19456, 32972, 4864, 57292, 37836, 60652, 27756, 40960, 65440, 24480, 8396, 32716, 27852, 32800, 46060, 37740]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_36 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [65440, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [65440, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [65440, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 43680, 10, 21770, 65484, 52352, 76, 13088, 65516, 13164, 65520, 61600, 80, 3920, 65530, 13184, 52256, 52332, 64160, 90, 1370] (by decide +kernel)
  (forall_split (big := [65450, 43680, 10, 65484, 52352, 65520, 61600, 80, 3920, 65530, 13184, 52332, 64160, 90, 1370]) (sm := [21770, 76, 13088, 65516, 13164, 52256]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_37 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [24480, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [24480, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [24480, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 26214, 43520, 65450, 2720, 40970, 62730, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 19584, 32844, 4896, 57324, 37740, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20640, 41040, 44880, 49200, 62460, 49980, 40960, 65440, 64000, 65530, 4992, 19488, 8268, 32748, 23200, 41050, 42330, 32800, 46060, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 2720, 62730, 49344, 64764, 19584, 32896, 51400, 65278, 61440, 65520, 20640, 41040, 44880, 49200, 62460, 49980, 64000, 65530, 4992, 23200, 41050, 42330, 51250, 64510, 51510]) (sm := [61166, 26214, 43520, 65450, 40970, 34850, 48110, 39270, 52224, 65484, 32844, 4896, 57324, 37740, 60652, 27756, 40960, 65440, 19488, 8268, 32748, 32800, 46060]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_38 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [64000, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [64000, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [64000, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [65450, 20480, 64170, 20650, 64764, 65484, 51200, 1228, 12800, 65228, 14028, 65278, 65520, 2560, 64240, 2800, 65440, 65530, 460, 64460, 51660, 23040, 64160, 23200, 64510] (by decide +kernel)
  (forall_split (big := [20480, 64170, 64764, 65228, 65278, 65520, 2560, 64240, 2800, 65440, 460, 51660, 23040, 64160, 23200]) (sm := [65450, 20650, 65484, 51200, 1228, 12800, 14028, 65530, 64460, 64510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_40 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [8320, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [8320, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [8320, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35370, 8840, 34850, 48110, 39270, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 128, 52300, 8192, 60620, 60492, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 12480, 49200, 62460, 49980, 57088, 65408, 57216, 40960, 24320, 65440, 24480, 64000, 65530, 32800, 55930, 46060, 37740, 13000, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35370, 8840, 34850, 48110, 39270, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 128, 52300, 8192, 60620, 60492, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 12480, 49200, 62460, 49980, 57088, 65408, 57216, 40960, 24320, 65440, 24480, 64000, 65530, 32800, 55930, 46060, 37740, 13000, 51250, 64510, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_41 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [4940, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [4940, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [4940, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 520, 43170, 48110, 47590, 8840, 34850, 39270, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 76, 52352, 4864, 57292, 57216, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 4160, 57520, 62460, 58300, 12480, 49200, 49980, 60416, 65356, 60492, 40960, 24320, 65440, 24480, 64000, 65530, 8320, 46060, 4680, 59570, 64510, 59830, 32800, 37740, 13000, 51250, 51510] (by decide +kernel)
  (forall_split (big := [34952, 20560, 23130, 520, 43170, 8840, 49344, 12336, 64764, 15420, 52352, 57216, 32896, 51400, 12850, 65278, 13878, 61440, 65520, 4160, 57520, 62460, 58300, 12480, 49200, 49980, 65356, 60492, 64000, 65530, 8320, 4680, 59570, 64510, 59830, 13000, 51250, 51510]) (sm := [8738, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 48110, 47590, 34850, 39270, 52224, 13056, 65484, 76, 4864, 57292, 19532, 8224, 60652, 27756, 60416, 40960, 24320, 65440, 24480, 46060, 32800, 37740]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_42 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [32800, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [32800, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [32800, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 43520, 65450, 10890, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 32768, 19660, 32, 52460, 19692, 32896, 60652, 51400, 65278, 61440, 65520, 28880, 49200, 62460, 49980, 32512, 65312, 32544, 40960, 65440, 64000, 65530, 46060, 31450, 37740, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 10890, 34850, 49344, 64764, 32896, 51400, 65278, 61440, 65520, 28880, 49200, 62460, 49980, 64000, 65530, 31450, 51250, 64510, 51510]) (sm := [61166, 43520, 65450, 48110, 39270, 52224, 65484, 32768, 19660, 32, 52460, 19692, 60652, 32512, 65312, 32544, 40960, 65440, 46060, 37740]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_43 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [46060, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [46060, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [46060, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 41640, 2050, 48110, 6470, 49344, 64764, 52224, 65484, 32972, 19456, 13088, 65516, 32544, 60652, 51400, 65278, 61440, 65520, 45280, 16400, 62460, 17180, 49200, 49980, 45824, 236, 19692, 65440, 64000, 65530, 45800, 18450, 64510, 18710, 51250, 51510] (by decide +kernel)
  (forall_split (big := [41640, 2050, 48110, 49344, 64764, 51400, 65278, 61440, 65520, 45280, 16400, 62460, 17180, 49200, 49980, 64000, 65530, 45800, 18450, 64510, 18710, 51250, 51510]) (sm := [61166, 65450, 6470, 52224, 65484, 32972, 19456, 13088, 65516, 32544, 60652, 45824, 236, 19692, 65440]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_44 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [37740, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [37740, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [37740, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 33320, 10370, 48110, 14790, 39270, 49344, 64764, 52224, 65484, 32844, 19584, 4896, 57324, 60652, 51400, 65278, 61440, 65520, 36960, 24720, 62460, 25500, 49200, 49980, 37632, 27648, 108, 65388, 40960, 65440, 64000, 65530, 46060, 37480, 26770, 64510, 27030, 51250, 51510] (by decide +kernel)
  (forall_split (big := [10370, 14790, 39270, 49344, 64764, 19584, 51400, 65278, 61440, 65520, 36960, 24720, 62460, 25500, 49200, 49980, 65388, 64000, 65530, 37480, 26770, 64510, 27030, 51250, 51510]) (sm := [61166, 43520, 65450, 33320, 48110, 52224, 65484, 32844, 4896, 57324, 60652, 37632, 27648, 108, 40960, 65440, 46060]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_45 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13000, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13000, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13000, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 34850, 4160, 47850, 39010, 48110, 39270, 49344, 64764, 15420, 52224, 13056, 65484, 200, 52228, 12800, 65228, 65028, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 49200, 520, 62200, 49720, 62460, 49980, 52480, 65480, 52680, 40960, 24320, 65440, 24480, 64000, 65530, 4680, 32800, 45800, 37480, 51250, 46060, 37740, 64510, 51510] (by decide +kernel)
  (forall_split (big := [61166, 20560, 23130, 21760, 4160, 47850, 49344, 64764, 15420, 65228, 65028, 32896, 19532, 60652, 27756, 65278, 61440, 65520, 49200, 520, 62200, 49720, 62460, 49980, 52480, 52680, 40960, 24320, 65440, 24480, 4680, 32800, 45800, 37480, 46060, 37740]) (sm := [34952, 17476, 26214, 43520, 65450, 21930, 34850, 39010, 48110, 39270, 52224, 13056, 65484, 200, 52228, 12800, 51400, 13878, 65480, 64000, 65530, 51250, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_46_13 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [8840, 260, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [8840, 260, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [8840, 260, 13260, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 34850, 43950, 48110, 39270, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 136, 52292, 8704, 61132, 60996, 52424, 52684, 52680, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 520, 62200, 53880, 61940, 12480, 49200, 62460, 49980, 56576, 65416, 56712, 65024, 65284, 65028, 40960, 24320, 65440, 24480, 64000, 65530, 9100, 32800, 41640, 33320, 55410, 13000, 41380, 64510, 46060, 37740, 51250, 51510] (by decide +kernel)
  (forall_split (big := [20560, 23130, 49344, 12336, 64764, 15420, 52684, 32896, 19532, 60652, 27756, 61440, 65520, 53360, 520, 62200, 53880, 61940, 12480, 49200, 62460, 49980, 65024, 40960, 24320, 65440, 24480, 9100, 32800, 41640, 33320, 13000, 41380, 46060, 37740]) (sm := [34952, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 34850, 43950, 48110, 39270, 52224, 13056, 65484, 136, 52292, 8704, 61132, 60996, 52424, 52680, 51400, 12850, 65278, 13878, 56576, 65416, 56712, 65284, 65028, 64000, 65530, 55410, 64510, 51250, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_46_31 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [32896, 260, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [32896, 260, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [32896, 260, 13260, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 61166, 43520, 65450, 10794, 43950, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 52424, 52684, 52680, 60652, 51400, 65278, 61440, 65520, 28784, 61940, 49200, 62460, 49980, 32768, 32512, 128, 65408, 32640, 65024, 65284, 65028, 40960, 65440, 64000, 65530, 33156, 13132, 46028, 45900, 31354, 41380, 64510, 46060, 37740, 51250, 51510] (by decide +kernel)
  (forall_split (big := [34952, 61166, 43520, 65450, 10794, 43950, 34850, 48110, 39270, 49344, 64764, 52224, 65484, 52424, 52684, 52680, 60652, 51400, 65278, 61440, 65520, 28784, 61940, 49200, 62460, 49980, 32768, 32512, 128, 65408, 32640, 65024, 65284, 65028, 40960, 65440, 64000, 65530, 33156, 13132, 46028, 45900, 31354, 41380, 64510, 46060, 37740, 51250, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_46_65 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [8320, 260, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [8320, 260, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [8320, 260, 13260, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35370, 43950, 8840, 34850, 48110, 39270, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 128, 52300, 8192, 60620, 60492, 52424, 52684, 52680, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 61940, 12480, 49200, 62460, 49980, 57088, 65408, 57216, 65024, 65284, 65028, 40960, 24320, 65440, 24480, 64000, 65530, 8580, 32800, 55930, 13000, 41380, 64510, 46060, 37740, 51250, 51510] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 35370, 43950, 8840, 34850, 48110, 39270, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 128, 52300, 8192, 60620, 60492, 52424, 52684, 52680, 32896, 19532, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 53360, 61940, 12480, 49200, 62460, 49980, 57088, 65408, 57216, 65024, 65284, 65028, 40960, 24320, 65440, 24480, 64000, 65530, 8580, 32800, 55930, 13000, 41380, 64510, 46060, 37740, 51250, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_46 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [260, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [260, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [260, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 43950, 8840, 34850, 4420, 48110, 39270, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 4, 52424, 256, 52684, 52680, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61940, 12480, 49200, 780, 62460, 49980, 65024, 65284, 65028, 40960, 24320, 65440, 24480, 64000, 1280, 65530, 1530, 13000, 41380, 64510, 8320, 4940, 32800, 46060, 37740, 51250, 51510] (by decide +kernel)
  (forall_split (big := [34952, 8738, 17476, 61166, 26214, 2570, 20560, 23130, 43520, 21760, 65450, 21930, 43950, 8840, 34850, 4420, 48110, 39270, 49344, 3084, 12336, 64764, 15420, 52224, 13056, 65484, 4, 52424, 256, 52684, 52680, 32896, 19532, 8224, 60652, 27756, 51400, 1028, 12850, 65278, 13878, 61440, 3840, 65520, 4080, 61940, 12480, 49200, 780, 62460, 49980, 65024, 65284, 65028, 40960, 24320, 65440, 24480, 64000, 1280, 65530, 1530, 13000, 41380, 64510, 8320, 4940, 32800, 46060, 37740, 51250, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_22_46_13, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_22_46_31, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_22_46_65, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_47 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [51250, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [51250, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [51250, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 16400, 60090, 25240, 64764, 52224, 65484, 51200, 1228, 50, 52478, 1278, 60652, 51400, 65278, 61440, 65520, 2050, 63730, 14530, 62460, 14080, 65330, 14130, 65440, 64000, 65530, 64510, 18450, 59570, 26770, 51510] (by decide +kernel)
  (forall_split (big := [61166, 16400, 60090, 64764, 60652, 65278, 61440, 65520, 2050, 63730, 14530, 62460, 65440, 18450, 59570, 26770]) (sm := [65450, 25240, 52224, 65484, 51200, 1228, 50, 52478, 1278, 51400, 14080, 65330, 14130, 64000, 65530, 64510, 51510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22_49 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [51510, 13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [51510, 13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [51510, 13260, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 65450, 16660, 60350, 25500, 64764, 52224, 65484, 51204, 1224, 306, 52734, 60652, 65278, 61440, 65520, 2310, 63990, 14790, 62460, 51456, 13824, 54, 65334, 65440, 64000, 65530, 64510, 18710, 59830, 27030] (by decide +kernel)
  (forall_split (big := [61166, 16660, 25500, 64764, 306, 60652, 65278, 61440, 65520, 2310, 63990, 14790, 62460, 51456, 65440, 18710, 59830, 27030]) (sm := [65450, 60350, 52224, 65484, 51204, 1224, 52734, 13824, 54, 65334, 64000, 65530, 64510]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_22 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [13260, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 49344, 64764, 15420, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 40960, 24320, 65440, 24480, 64000, 65530, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510] (by decide +kernel)
  (forall_split (big := [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 49344, 64764, 15420, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 40960, 24320, 65440, 24480, 64000, 65530, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [MainS2_22_0, MainS2_22_1, MainS2_22_2, MainS2_22_3, MainS2_22_4, MainS2_22_5, MainS2_22_6, MainS2_22_7, MainS2_22_8, MainS2_22_9, MainS2_22_10, MainS2_22_11, MainS2_22_12, MainS2_22_13, MainS2_22_14, MainS2_22_15, MainS2_22_16, MainS2_22_17, MainS2_22_18, MainS2_22_19, MainS2_22_20, MainS2_22_21, MainS2_22_22, MainS2_22_23, MainS2_22_24, MainS2_22_25, MainS2_22_26, MainS2_22_27, MainS2_22_28, MainS2_22_29, MainS2_22_30, MainS2_22_31, MainS2_22_32, MainS2_22_33, MainS2_22_34, MainS2_22_35, MainS2_22_36, MainS2_22_37, MainS2_22_38, (by decide +kernel), MainS2_22_40, MainS2_22_41, MainS2_22_42, MainS2_22_43, MainS2_22_44, MainS2_22_45, MainS2_22_46, MainS2_22_47, (by decide +kernel), MainS2_22_49])
  (by decide +kernel))


end Sort22d
end SortVsCheck
