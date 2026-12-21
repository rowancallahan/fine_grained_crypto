module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS2_36 : gmS 2 U9_20 U9_21 FM9_20 FM9_21 CS20 CS21 ZS20 ZS21 tgM 8 5 [65520, 41120, 64250] (stS 2 false U9_20 FM9_20 CS20 FS20 [65520, 41120, 64250]) (stS 2 true U9_21 FM9_21 CS21 FS21 [65520, 41120, 64250]) :=
  gmS_split (k := 4) (by decide +kernel) [43680, 10, 21840, 65530, 21850, 52416, 12, 13104, 65532, 13116, 24400, 64240, 1290] (by decide +kernel)
  (forall_split (big := [43680, 10, 21840, 65530, 21850, 52416, 12, 13104, 65532, 13116, 24400, 64240, 1290]) (sm := []) (by decide +kernel)
  (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)])
  (by decide +kernel))


end Sort22d
end SortVsCheck
