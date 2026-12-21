module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_38 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [40960, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [40960, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [40960, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [61166, 43520, 65450, 2730, 49344, 64764, 52224, 65484, 32768, 19660, 8192, 60620, 27852, 60652, 51400, 65278, 61440, 65520, 20720, 65440, 64000, 65530, 23290] (by decide +kernel)
  (forall_split (big := [43520, 2730, 49344, 64764, 19660, 27852, 51400, 65278, 61440, 65520, 20720, 64000, 65530, 23290]) (sm := [61166, 65450, 52224, 65484, 32768, 8192, 60620, 60652, 65440]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))

theorem MainS2_39 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [24320, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [24320, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [24320, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [34952, 61166, 26214, 43520, 65450, 2560, 41130, 62890, 49344, 64764, 52224, 65484, 19456, 32972, 4864, 57292, 37836, 32896, 60652, 27756, 51400, 65278, 61440, 65520, 20480, 41200, 45040, 40960, 65440, 24480, 64000, 65530, 23040, 41210, 42490] (by decide +kernel)
  (forall_split (big := [34952, 2560, 41130, 49344, 64764, 32896, 51400, 65278, 61440, 65520, 20480, 41200, 45040, 64000, 65530, 23040, 41210, 42490]) (sm := [61166, 26214, 43520, 65450, 62890, 52224, 65484, 19456, 32972, 4864, 57292, 37836, 60652, 27756, 40960, 65440, 24480]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
