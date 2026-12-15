module

public import SortVsCheck.Defs
public import SortVsCheck.SmallCases

/-!
# New upper-bound sorters found by annealing

Explicit `B₂` sorters with fewer gates than the previously best known ones
(`SORT(2,4) ≤ 24` vs 25; `SORT(3,3) ≤ 50` is in `NewUpper33`); correctness and size by `decide +kernel`.
-/

@[expose] public section

namespace SortVsCheck.NewUpper
open Cslib.Circuits SortVsCheck SortVsCheck.SmallCases

/-- Two 4-bit keys sorter (24 gates). -/
def sort24 : Circuit (fullSignature 2 Bool) (2 * 4) (2 * 4) :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨0, by decide⟩) (.input ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨1, by decide⟩) (.input ⟨5, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨2, by decide⟩) (.input ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨3, by decide⟩) (.input ⟨7, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true true) (cond b false true)) (.gate ⟨2, by decide⟩) (.input ⟨7, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false false)) (.input ⟨6, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.gate ⟨5, by decide⟩) (.gate ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.input ⟨1, by decide⟩) (.gate ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false false) (cond b true false)) (.gate ⟨7, by decide⟩) (.gate ⟨1, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.gate ⟨8, by decide⟩) (.gate ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.input ⟨0, by decide⟩) (.gate ⟨9, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false false) (cond b true false)) (.gate ⟨10, by decide⟩) (.gate ⟨0, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.gate ⟨11, by decide⟩) (.gate ⟨9, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false false)) (.gate ⟨12, by decide⟩) (.gate ⟨1, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false false)) (.gate ⟨12, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false false)) (.gate ⟨12, by decide⟩) (.gate ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b false false)) (.input ⟨0, by decide⟩) (.gate ⟨0, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨1, by decide⟩) (.gate ⟨13, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨2, by decide⟩) (.gate ⟨14, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨3, by decide⟩) (.gate ⟨15, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true true) (cond b true false)) (.gate ⟨0, by decide⟩) (.input ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨5, by decide⟩) (.gate ⟨13, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨6, by decide⟩) (.gate ⟨14, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨7, by decide⟩) (.gate ⟨15, by decide⟩)),
    fun k =>
      if k.val = 0 then (.gate ⟨16, by decide⟩) else
      if k.val = 1 then (.gate ⟨17, by decide⟩) else
      if k.val = 2 then (.gate ⟨18, by decide⟩) else
      if k.val = 3 then (.gate ⟨19, by decide⟩) else
      if k.val = 4 then (.gate ⟨20, by decide⟩) else
      if k.val = 5 then (.gate ⟨21, by decide⟩) else
      if k.val = 6 then (.gate ⟨22, by decide⟩) else
      (.gate ⟨23, by decide⟩)⟩

theorem sort24_correct : Sorts B2 sort24 := by decide +kernel
theorem sort24_size : sort24.size = 24 := by decide +kernel

end SortVsCheck.NewUpper
