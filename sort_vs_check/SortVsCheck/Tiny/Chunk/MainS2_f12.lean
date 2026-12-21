module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_18 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [52224, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [52224, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [52224, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [61166, 65450, 34816, 8874, 17408, 61098, 26282, 64764, 65484, 60652, 65278, 61440, 65520, 49152, 12528, 3072, 64752, 15600, 65440, 64000, 65530, 32768, 19456, 8352, 60576, 27808, 51200, 1024, 13050, 65274, 14074] (by decide +kernel)
  (forall_split (big := [64764, 65278, 61440, 65520, 49152, 12528, 3072, 64752, 15600, 64000, 8352, 65274]) (sm := [61166, 65450, 34816, 8874, 17408, 61098, 26282, 65484, 60652, 65440, 65530, 32768, 19456, 60576, 27808, 51200, 1024, 13050, 14074]) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
