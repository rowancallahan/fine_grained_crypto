module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_43 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [64000, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [64000, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [64000, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [65450, 20480, 64170, 20650, 64764, 65484, 51200, 1228, 12800, 65228, 14028, 65278, 65520, 2560, 64240, 2800, 65440, 65530, 23040, 64160, 23200] (by decide +kernel)
  (forall_split (big := [20480, 64170, 64764, 65228, 65278, 65520, 2560, 64240, 2800, 65440, 23040, 64160, 23200]) (sm := [65450, 20650, 65484, 51200, 1228, 12800, 14028, 65530]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
