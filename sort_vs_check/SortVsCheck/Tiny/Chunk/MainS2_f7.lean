module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_12_2_36 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 3 [4488, 26214, 21930, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [4488, 26214, 21930, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [4488, 26214, 21930, 41120, 64250]) :=
  gmS_split (k := 2) (by decide +kernel) [34952, 8738, 17476, 61166, 20560, 23130, 43520, 21760, 65450, 136, 43554, 4352, 48042, 47906, 49344, 12336, 64764, 15420, 52224, 13056, 65484, 13260, 52292, 56780, 56644, 17544, 34884, 56814, 39270, 32896, 19532, 8224, 60652, 27756, 51400, 12850, 65278, 13878, 61440, 65520, 4224, 57456, 264, 61944, 57720, 24672, 37008, 63222, 38550, 20640, 41040, 62970, 42330, 60928, 65416, 61064, 26112, 39168, 65382, 40960, 24320, 65440, 24480, 64000, 65530, 30702, 17442, 128, 4360, 40992, 45480, 45352, 4232, 256, 60018, 64506, 60274, 8772, 17990, 59110, 50886, 25186, 39064, 40092, 21770, 62890, 62730, 20650, 43600, 44880] (by decide +kernel)
  (forall_split (big := [20560, 23130, 49344, 12336, 64764, 15420, 27756, 13878, 61440, 65520, 4224, 57456, 264, 61944, 57720, 24672, 37008, 63222, 38550, 20640, 41040, 62970, 42330, 24480, 50886, 40092, 62730, 44880]) (sm := [34952, 8738, 17476, 61166, 43520, 21760, 65450, 136, 43554, 4352, 48042, 47906, 52224, 13056, 65484, 13260, 52292, 56780, 56644, 17544, 34884, 56814, 39270, 32896, 19532, 8224, 60652, 51400, 12850, 65278, 60928, 65416, 61064, 26112, 39168, 65382, 40960, 24320, 65440, 64000, 65530, 30702, 17442, 128, 4360, 40992, 45480, 45352, 4232, 256, 60018, 64506, 60274, 8772, 17990, 59110, 25186, 39064, 21770, 62890, 20650, 43600]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_12_2 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [26214, 21930, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [26214, 21930, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [26214, 21930, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 43520, 65450, 49344, 64764, 52224, 65484, 34884, 56814, 39270, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 24672, 37008, 1542, 63222, 38550, 41040, 62970, 42330, 26112, 39168, 102, 65382, 40960, 65440, 64000, 65530, 17442, 8772, 4488, 30702, 17990, 59110, 50886, 25186, 39064, 40092, 62890, 62730, 43600, 44880] (by decide +kernel)
  (forall_split (big := [49344, 64764, 27756, 61440, 65520, 24672, 37008, 1542, 63222, 38550, 41040, 62970, 42330, 4488, 50886, 40092, 62730, 44880]) (sm := [34952, 61166, 43520, 65450, 52224, 65484, 34884, 56814, 39270, 32896, 60652, 51400, 65278, 26112, 39168, 102, 65382, 40960, 65440, 64000, 65530, 17442, 8772, 30702, 17990, 59110, 25186, 39064, 62890, 43600]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_12_2_36, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_12_14 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [39270, 21930, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [39270, 21930, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [39270, 21930, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 34850, 8840, 4420, 48110, 49344, 64764, 52224, 65484, 56814, 60652, 51400, 65278, 61440, 65520, 36960, 24720, 2310, 63990, 27030, 41040, 62970, 42330, 39168, 26112, 102, 65382, 40960, 65440, 64000, 65530, 32800, 6470, 8320, 47590, 14790, 39010, 260, 25240, 64510, 25500, 62890, 62730, 43600, 44880] (by decide +kernel)
  (forall_split (big := [49344, 64764, 61440, 65520, 36960, 24720, 2310, 63990, 27030, 41040, 62970, 42330, 8320, 260, 62730, 44880]) (sm := [61166, 43520, 65450, 34850, 8840, 4420, 48110, 52224, 65484, 56814, 60652, 51400, 65278, 39168, 26112, 102, 65382, 40960, 65440, 64000, 65530, 32800, 6470, 47590, 14790, 39010, 25240, 64510, 25500, 62890, 43600]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_12 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [21930, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [21930, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [21930, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 26214, 23130, 43520, 65450, 49344, 64764, 52224, 65484, 17544, 34884, 4386, 56814, 39270, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20640, 41040, 1290, 62970, 42330, 40960, 24320, 65440, 24480, 64000, 65530, 21770, 62890, 62730, 20650, 43600, 44880] (by decide +kernel)
  (forall_split (big := [26214, 23130, 49344, 64764, 39270, 32896, 27756, 65278, 61440, 65520, 20640, 41040, 1290, 62970, 42330, 24480, 62730, 44880]) (sm := [34952, 61166, 43520, 65450, 52224, 65484, 17544, 34884, 4386, 56814, 60652, 51400, 40960, 24320, 65440, 64000, 65530, 21770, 62890, 20650, 43600]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [MainS2_12_2, (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_12_14, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_13 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [49344, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [49344, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [49344, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [61166, 65450, 10794, 16448, 60138, 27242, 64764, 52224, 65484, 60652, 51400, 65278, 61440, 65520, 49152, 16128, 192, 65472, 16320, 65440, 64000, 65530, 57568, 24672, 14906] (by decide +kernel)
  (forall_split (big := [61166, 65450, 10794, 16448, 60138, 27242, 64764, 52224, 65484, 60652, 51400, 65278, 61440, 65520, 49152, 16128, 192, 65472, 16320, 65440, 64000, 65530, 57568, 24672, 14906]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
