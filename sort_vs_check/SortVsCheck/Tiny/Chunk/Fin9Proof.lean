module

public import SortVsCheck.Tiny.Sort22dBase9
public import SortVsCheck.Tiny.Chunk.Rig0f
public import SortVsCheck.Tiny.Chunk.Rig0t
public import SortVsCheck.Tiny.Chunk.MainS0
public import SortVsCheck.Tiny.Chunk.Rig2f
public import SortVsCheck.Tiny.Chunk.Rig2t
public import SortVsCheck.Tiny.Chunk.MainS2

@[expose] public section

namespace SortVsCheck

namespace Sort22d

open Sort22b Sort22c

set_option maxRecDepth 100000

set_option maxHeartbeats 0

theorem fin9_0 : Fin9 0 :=
  ⟨U9_00, U9_01, FM9_00, FM9_01, Rig0f, Rig0t, gm_of_gmS_0 MainS0⟩

theorem fin9_2 : Fin9 2 :=
  ⟨U9_20, U9_21, FM9_20, FM9_21, Rig2f, Rig2t, gm_of_gmS_2 MainS2⟩

end Sort22d

theorem twoKeyBase9 : TwoKeyBase9 := twoKeyBase9_of_fin9 Sort22d.fin9_0 Sort22d.fin9_2

end SortVsCheck
