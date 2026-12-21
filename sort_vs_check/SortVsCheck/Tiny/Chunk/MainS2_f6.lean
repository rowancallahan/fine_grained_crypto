module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_10_0 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [34952, 21760, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [34952, 21760, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [34952, 21760, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 49344, 64764, 52224, 65484, 35020, 56780, 39372, 60652, 51400, 65278, 61440, 65520, 28784, 2056, 63736, 30840, 41200, 62960, 42480, 34816, 30464, 136, 65416, 30600, 40960, 65440, 64000, 65530, 56712, 43176, 10280, 29298, 62880, 43770, 45050] (by decide +kernel)
  (forall_split (big := [49344, 64764, 51400, 65278, 61440, 65520, 28784, 2056, 63736, 30840, 41200, 62960, 42480, 43176, 43770]) (sm := [61166, 43520, 65450, 52224, 65484, 35020, 56780, 39372, 60652, 34816, 30464, 136, 65416, 30600, 40960, 65440, 64000, 65530, 56712, 10280, 29298, 62880, 45050]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_10_16 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [32896, 21760, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [32896, 21760, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [32896, 21760, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 43520, 65450, 10794, 49344, 64764, 52224, 65484, 35020, 56780, 39372, 60652, 51400, 65278, 61440, 65520, 28784, 41200, 62960, 42480, 32768, 32512, 128, 65408, 32640, 40960, 65440, 64000, 65530, 54656, 31354, 62880, 43770, 45050] (by decide +kernel)
  (forall_split (big := [34952, 49344, 64764, 51400, 65278, 61440, 65520, 28784, 41200, 62960, 42480, 128, 65408, 64000, 65530, 31354, 43770, 45050]) (sm := [61166, 43520, 65450, 10794, 52224, 65484, 35020, 56780, 39372, 60652, 32768, 32512, 32640, 40960, 65440, 54656, 62880]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_10 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [21760, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [21760, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [21760, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 26214, 23130, 43520, 65450, 21930, 49344, 64764, 52224, 65484, 17408, 35020, 4352, 56780, 39372, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20480, 41200, 62960, 42480, 40960, 24320, 65440, 24480, 64000, 65530, 62880, 43770, 45050] (by decide +kernel)
  (forall_split (big := [34952, 23130, 49344, 64764, 32896, 51400, 65278, 61440, 65520, 20480, 41200, 62960, 42480, 24320, 64000, 65530, 43770, 45050]) (sm := [61166, 26214, 43520, 65450, 21930, 52224, 65484, 17408, 35020, 4352, 56780, 39372, 60652, 27756, 40960, 65440, 24480, 62880]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [MainS2_10_0, (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_10_16, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_11 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [65450, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [65450, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [65450, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [65484, 52360, 68, 13090, 65518, 13158, 65520, 61600, 80, 3850, 65530, 3930, 24330, 64170, 1360] (by decide +kernel)
  (forall_split (big := [65520, 61600, 80, 3850, 65530, 3930, 64170, 1360]) (sm := [65484, 52360, 68, 13090, 65518, 13158, 24330]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
