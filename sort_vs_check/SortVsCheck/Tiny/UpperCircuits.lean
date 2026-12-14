module

public import SortVsCheck.Defs
public import SortVsCheck.SmallCases

/-!
# Constructed upper-bound circuits

Explicit `B₂` circuits (constructions, not minimality claims) for `sort51`, `sort23`, `sort32`
and `check23`; correctness and size are verified by `decide +kernel`.
-/

@[expose] public section

namespace SortVsCheck.UpperCircuits
open Cslib.Circuits SortVsCheck SortVsCheck.SmallCases

/-- Ripple comparator (9 gates). -/
def check23 : Circuit (fullSignature 2 Bool) (2 * 3) 1 :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => !a || b) (.input ⟨2, by decide⟩) (.input ⟨5, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨1, by decide⟩) (.input ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨0, by decide⟩) (.input ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨1, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨0, by decide⟩) (.gate ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨0, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨4, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨5, by decide⟩) (.gate ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨4, by decide⟩) (.gate ⟨7, by decide⟩)),
    fun _ => (.gate ⟨8, by decide⟩)⟩

theorem check23_correct : ChecksSorted B2 check23 := by decide +kernel
theorem check23_size : check23.size = 9 := by decide +kernel

/-- Three-comparator network of optimal SORT(2,2) boxes (27 gates). -/
def sort32 : Circuit (fullSignature 2 Bool) (3 * 2) (3 * 2) :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => a || b) (.input ⟨0, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨1, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨0, by decide⟩) (.gate ⟨0, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨1, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨2, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨0, by decide⟩) (.gate ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨3, by decide⟩) (.gate ⟨5, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨3, by decide⟩) (.gate ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨1, by decide⟩) (.gate ⟨7, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨0, by decide⟩) (.input ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨7, by decide⟩) (.input ⟨5, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨0, by decide⟩) (.gate ⟨9, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.gate ⟨7, by decide⟩) (.gate ⟨11, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨4, by decide⟩) (.gate ⟨11, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨0, by decide⟩) (.gate ⟨13, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨5, by decide⟩) (.gate ⟨14, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨12, by decide⟩) (.gate ⟨15, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨10, by decide⟩) (.gate ⟨16, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨4, by decide⟩) (.gate ⟨13, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨8, by decide⟩) (.gate ⟨17, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨4, by decide⟩) (.gate ⟨18, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.gate ⟨8, by decide⟩) (.gate ⟨20, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.gate ⟨13, by decide⟩) (.gate ⟨20, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨4, by decide⟩) (.gate ⟨22, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.gate ⟨17, by decide⟩) (.gate ⟨23, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨21, by decide⟩) (.gate ⟨24, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨19, by decide⟩) (.gate ⟨25, by decide⟩)),
    fun k =>
      if k.val = 0 then (.gate ⟨22, by decide⟩) else
      if k.val = 1 then (.gate ⟨26, by decide⟩) else
      if k.val = 2 then (.gate ⟨18, by decide⟩) else
      if k.val = 3 then (.gate ⟨25, by decide⟩) else
      if k.val = 4 then (.gate ⟨9, by decide⟩) else
      (.gate ⟨16, by decide⟩)⟩

theorem sort32_correct : Sorts B2 sort32 := by decide +kernel
theorem sort32_size : sort32.size = 27 := by decide +kernel

/-- Ripple comparator and conditional swap (18 gates). -/
def sort23 : Circuit (fullSignature 2 Bool) (2 * 3) (2 * 3) :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => !a || b) (.input ⟨2, by decide⟩) (.input ⟨5, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨1, by decide⟩) (.input ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨0, by decide⟩) (.input ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨1, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨0, by decide⟩) (.gate ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨0, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨4, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨5, by decide⟩) (.gate ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨4, by decide⟩) (.gate ⟨7, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨2, by decide⟩) (.input ⟨5, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.input ⟨0, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.input ⟨0, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.gate ⟨1, by decide⟩) (.gate ⟨8, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨1, by decide⟩) (.gate ⟨12, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨4, by decide⟩) (.gate ⟨12, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.gate ⟨9, by decide⟩) (.gate ⟨8, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨2, by decide⟩) (.gate ⟨15, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨5, by decide⟩) (.gate ⟨15, by decide⟩)),
    fun k =>
      if k.val = 0 then (.gate ⟨10, by decide⟩) else
      if k.val = 1 then (.gate ⟨13, by decide⟩) else
      if k.val = 2 then (.gate ⟨16, by decide⟩) else
      if k.val = 3 then (.gate ⟨11, by decide⟩) else
      if k.val = 4 then (.gate ⟨14, by decide⟩) else
      (.gate ⟨17, by decide⟩)⟩

theorem sort23_correct : Sorts B2 sort23 := by decide +kernel
theorem sort23_size : sort23.size = 18 := by decide +kernel

/-- Two full adders and threshold decoding (16 gates). -/
def sort51 : Circuit (fullSignature 2 Bool) (5 * 1) (5 * 1) :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => a != b) (.input ⟨0, by decide⟩) (.input ⟨1, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨0, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.input ⟨0, by decide⟩) (.input ⟨1, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨0, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨2, by decide⟩) (.gate ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨1, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨5, by decide⟩) (.input ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨1, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨5, by decide⟩) (.input ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨7, by decide⟩) (.gate ⟨8, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨4, by decide⟩) (.gate ⟨9, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨4, by decide⟩) (.gate ⟨9, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨6, by decide⟩) (.gate ⟨11, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨6, by decide⟩) (.gate ⟨10, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨6, by decide⟩) (.gate ⟨11, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨14, by decide⟩) (.gate ⟨10, by decide⟩)),
    fun k =>
      if k.val = 0 then (.gate ⟨13, by decide⟩) else
      if k.val = 1 then (.gate ⟨10, by decide⟩) else
      if k.val = 2 then (.gate ⟨15, by decide⟩) else
      if k.val = 3 then (.gate ⟨11, by decide⟩) else
      (.gate ⟨12, by decide⟩)⟩

theorem sort51_correct : Sorts B2 sort51 := by decide +kernel
theorem sort51_size : sort51.size = 16 := by decide +kernel

end SortVsCheck.UpperCircuits
