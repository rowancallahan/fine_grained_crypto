module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_43 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [64000, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [64000, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [64000, 41120, 64250]) := by decide +kernel


end Sort22d
end SortVsCheck
