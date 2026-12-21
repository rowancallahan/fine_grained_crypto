module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_31 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [65278, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [65278, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [65278, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [65450, 21588, 65484, 65520, 3598, 65024, 256, 254, 65534, 510, 65440, 65530, 24158] (by decide +kernel)
  (forall_split (big := [65450, 21588, 65484, 65520, 3598, 65024, 256, 254, 65534, 510, 65440, 65530, 24158]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
