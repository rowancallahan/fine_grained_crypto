module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_20_0 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [34952, 13056, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [34952, 13056, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [34952, 13056, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [61166, 43520, 65450, 34986, 48042, 39338, 49344, 64764, 52224, 65484, 60652, 51400, 65278, 61440, 65520, 28784, 2056, 63736, 30840, 49392, 62448, 50160, 34816, 30464, 136, 65416, 30600, 40960, 65440, 64000, 65530, 48008, 43176, 10280, 29298, 45984, 37792, 51450, 64506, 51706] (by decide +kernel)
  (forall_split (big := [49344, 64764, 51400, 61440, 65520, 28784, 2056, 63736, 30840, 49392, 62448, 50160, 43176]) (sm := [61166, 43520, 65450, 34986, 48042, 39338, 52224, 65484, 60652, 65278, 34816, 30464, 136, 65416, 30600, 40960, 65440, 64000, 65530, 48008, 10280, 29298, 45984, 37792, 51450, 64506, 51706]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_20_20 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [13260, 13056, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13260, 13056, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13260, 13056, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 34986, 48042, 39338, 49344, 64764, 15420, 52224, 65484, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12480, 49200, 780, 62460, 49980, 49392, 62448, 50160, 40960, 24320, 65440, 24480, 64000, 65530, 8320, 4940, 32800, 46060, 37740, 13000, 260, 51250, 64510, 51510, 32928, 45984, 37792, 51450, 64506, 51706] (by decide +kernel)
  (forall_split (big := [20560, 23130, 49344, 64764, 15420, 32896, 65278, 61440, 65520, 12480, 49200, 780, 62460, 49980, 49392, 62448, 50160, 8320, 260]) (sm := [34952, 17476, 61166, 26214, 43520, 21760, 65450, 21930, 8840, 34850, 4420, 48110, 39270, 34986, 48042, 39338, 52224, 65484, 19532, 60652, 27756, 51400, 13878, 40960, 24320, 65440, 24480, 64000, 65530, 4940, 32800, 46060, 37740, 13000, 51250, 64510, 51510, 32928, 45984, 37792, 51450, 64506, 51706]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_20_21 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 4 [32896, 13056, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [32896, 13056, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [32896, 13056, 41120, 64250]) :=
  gmS_split (k := 3) (by decide +kernel) [34952, 61166, 43520, 65450, 10794, 34986, 48042, 39338, 49344, 64764, 52224, 65484, 60652, 51400, 65278, 61440, 65520, 28784, 49392, 62448, 50160, 32768, 32512, 128, 65408, 32640, 40960, 65440, 64000, 65530, 45952, 31354, 32928, 45984, 37792, 51450, 64506, 51706] (by decide +kernel)
  (forall_split (big := [34952, 49344, 64764, 51400, 65278, 61440, 65520, 28784, 49392, 62448, 50160, 128, 65408, 64000, 65530, 31354, 51450, 64506, 51706]) (sm := [61166, 43520, 65450, 10794, 34986, 48042, 39338, 52224, 65484, 60652, 32768, 32512, 32640, 40960, 65440, 45952, 32928, 45984, 37792]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_20 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [13056, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [13056, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [13056, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 17476, 61166, 26214, 20560, 23130, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 49344, 64764, 15420, 52224, 65484, 13260, 32896, 19532, 60652, 27756, 51400, 65278, 13878, 61440, 65520, 12288, 49392, 768, 62448, 50160, 40960, 24320, 65440, 24480, 64000, 65530, 8192, 4864, 32928, 45984, 37792, 12800, 256, 51450, 64506, 51706] (by decide +kernel)
  (forall_split (big := [34952, 20560, 23130, 49344, 64764, 15420, 13260, 32896, 51400, 65278, 13878, 61440, 65520, 12288, 49392, 768, 62448, 50160, 64000, 65530, 12800, 256, 51450, 64506, 51706]) (sm := [17476, 61166, 26214, 43520, 21760, 65450, 21930, 8704, 34986, 4352, 48042, 39338, 52224, 65484, 19532, 60652, 27756, 40960, 24320, 65440, 24480, 8192, 4864, 32928, 45984, 37792]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [MainS2_20_0, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), MainS2_20_20, MainS2_20_21, (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_21 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [65484, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [65484, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [65484, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [43656, 34, 21828, 65518, 21862, 65520, 61632, 48, 3852, 65532, 3900, 65530, 41088, 24396, 32, 65516, 24428, 64200, 1284, 50, 65534, 1334] (by decide +kernel)
  (forall_split (big := [65520, 61632, 48, 3852, 65532, 3900, 41088, 1284]) (sm := [43656, 34, 21828, 65518, 21862, 65530, 24396, 32, 65516, 24428, 64200, 50, 65534, 1334]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
