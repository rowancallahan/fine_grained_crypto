module

public import SortVsCheck.Tiny.Sort22dSplitSData

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem MainS0_23 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [32896, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [32896, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [32896, 41120, 64250]) := by decide +kernel

theorem MainS0_24 : gmS 0 U9_00 U9_01 FM9_00 FM9_01 CS00 CS01 ZS00 ZS01 tgM 8 5 [19532, 41120, 64250] (stS 0 false U9_00 FM9_00 CS00 FS00 [19532, 41120, 64250]) (stS 0 true U9_01 FM9_01 CS01 FS01 [19532, 41120, 64250]) := by decide +kernel


end Sort22d
end SortVsCheck
