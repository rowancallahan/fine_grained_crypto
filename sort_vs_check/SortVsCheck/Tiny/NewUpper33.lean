module

public import SortVsCheck.Defs
public import SortVsCheck.SmallCases
public import SortVsCheck.AverageCase

/-!
# New upper-bound sorter SORT(3,3) ≤ 50

Explicit `B₂` sorters with fewer gates than the previously best known ones
(`SORT(3,3) ≤ 50` vs 54; separate file to bound kernel memory); correctness and size by `decide +kernel`.
-/

@[expose] public section

set_option linter.unusedTactic false
namespace SortVsCheck.NewUpper
open Cslib.Circuits SortVsCheck SortVsCheck.SmallCases

/-- Three 3-bit keys sorter (50 gates). -/
def sort33 : Circuit (fullSignature 2 Bool) (3 * 3) (3 * 3) :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨0, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨1, by decide⟩) (.input ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨2, by decide⟩) (.input ⟨5, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨1, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false false)) (.gate ⟨3, by decide⟩) (.gate ⟨1, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨4, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.input ⟨0, by decide⟩) (.gate ⟨5, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false false)) (.gate ⟨6, by decide⟩) (.gate ⟨0, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.gate ⟨7, by decide⟩) (.gate ⟨5, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false false) (cond b false true)) (.gate ⟨0, by decide⟩) (.input ⟨0, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false false) (cond b true false)) (.gate ⟨8, by decide⟩) (.gate ⟨1, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b false false)) (.gate ⟨2, by decide⟩) (.gate ⟨8, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b true true)) (.gate ⟨9, by decide⟩) (.input ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.input ⟨1, by decide⟩) (.gate ⟨10, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.input ⟨2, by decide⟩) (.gate ⟨11, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true true) (cond b true false)) (.gate ⟨9, by decide⟩) (.gate ⟨0, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.input ⟨4, by decide⟩) (.gate ⟨10, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.input ⟨5, by decide⟩) (.gate ⟨11, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨9, by decide⟩) (.input ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨16, by decide⟩) (.input ⟨7, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨17, by decide⟩) (.input ⟨8, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨7, by decide⟩) (.input ⟨8, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false false)) (.gate ⟨21, by decide⟩) (.gate ⟨19, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨22, by decide⟩) (.input ⟨8, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.gate ⟨9, by decide⟩) (.gate ⟨23, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false false) (cond b true false)) (.gate ⟨24, by decide⟩) (.gate ⟨18, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.gate ⟨25, by decide⟩) (.gate ⟨23, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false false)) (.gate ⟨26, by decide⟩) (.gate ⟨19, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false false)) (.gate ⟨26, by decide⟩) (.gate ⟨20, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false false) (cond b true false)) (.gate ⟨18, by decide⟩) (.gate ⟨0, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.gate ⟨16, by decide⟩) (.gate ⟨27, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.gate ⟨17, by decide⟩) (.gate ⟨28, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.input ⟨7, by decide⟩) (.gate ⟨27, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨15, by decide⟩) (.input ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨13, by decide⟩) (.input ⟨7, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨14, by decide⟩) (.input ⟨8, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false false) (cond b true false)) (.gate ⟨33, by decide⟩) (.input ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false false)) (.gate ⟨21, by decide⟩) (.gate ⟨34, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨37, by decide⟩) (.input ⟨8, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.gate ⟨15, by decide⟩) (.gate ⟨38, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false false) (cond b true false)) (.gate ⟨39, by decide⟩) (.gate ⟨33, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b false true) (cond b true false)) (.gate ⟨40, by decide⟩) (.gate ⟨38, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨20, by decide⟩) (.gate ⟨31, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false false)) (.gate ⟨41, by decide⟩) (.gate ⟨34, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false false)) (.gate ⟨41, by decide⟩) (.gate ⟨35, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨13, by decide⟩) (.gate ⟨43, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨14, by decide⟩) (.gate ⟨44, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true true) (cond b false true)) (.gate ⟨29, by decide⟩) (.gate ⟨15, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨30, by decide⟩) (.gate ⟨43, by decide⟩))
    |>.gate (g2 (fun a b => cond a (cond b true false) (cond b false true)) (.gate ⟨31, by decide⟩) (.gate ⟨44, by decide⟩)),
    fun k =>
      if k.val = 0 then (.gate ⟨36, by decide⟩) else
      if k.val = 1 then (.gate ⟨45, by decide⟩) else
      if k.val = 2 then (.gate ⟨46, by decide⟩) else
      if k.val = 3 then (.gate ⟨47, by decide⟩) else
      if k.val = 4 then (.gate ⟨48, by decide⟩) else
      if k.val = 5 then (.gate ⟨49, by decide⟩) else
      if k.val = 6 then (.gate ⟨12, by decide⟩) else
      if k.val = 7 then (.gate ⟨32, by decide⟩) else
      (.gate ⟨42, by decide⟩)⟩

theorem sort33_chunk_fff : ∀ z : Fin 6 → Bool,
    SortsAt B2 sort33 (Fin.cons false (Fin.cons false (Fin.cons false z)) : Fin 9 → Bool) := by
  decide +kernel

theorem sort33_chunk_fft : ∀ z : Fin 6 → Bool,
    SortsAt B2 sort33 (Fin.cons false (Fin.cons false (Fin.cons true z)) : Fin 9 → Bool) := by
  decide +kernel

theorem sort33_chunk_ftf : ∀ z : Fin 6 → Bool,
    SortsAt B2 sort33 (Fin.cons false (Fin.cons true (Fin.cons false z)) : Fin 9 → Bool) := by
  decide +kernel

theorem sort33_chunk_ftt : ∀ z : Fin 6 → Bool,
    SortsAt B2 sort33 (Fin.cons false (Fin.cons true (Fin.cons true z)) : Fin 9 → Bool) := by
  decide +kernel

theorem sort33_chunk_tff : ∀ z : Fin 6 → Bool,
    SortsAt B2 sort33 (Fin.cons true (Fin.cons false (Fin.cons false z)) : Fin 9 → Bool) := by
  decide +kernel

theorem sort33_chunk_tft : ∀ z : Fin 6 → Bool,
    SortsAt B2 sort33 (Fin.cons true (Fin.cons false (Fin.cons true z)) : Fin 9 → Bool) := by
  decide +kernel

theorem sort33_chunk_ttf : ∀ z : Fin 6 → Bool,
    SortsAt B2 sort33 (Fin.cons true (Fin.cons true (Fin.cons false z)) : Fin 9 → Bool) := by
  decide +kernel

theorem sort33_chunk_ttt : ∀ z : Fin 6 → Bool,
    SortsAt B2 sort33 (Fin.cons true (Fin.cons true (Fin.cons true z)) : Fin 9 → Bool) := by
  decide +kernel

theorem sort33_correct : Sorts B2 sort33 := by
  intro y
  obtain ⟨a, b, c, z, rfl⟩ : ∃ (a b c : Bool) (z : Fin 6 → Bool),
      y = (Fin.cons a (Fin.cons b (Fin.cons c z)) : Fin 9 → Bool) :=
    ⟨y 0, y 1, y 2, fun i => y i.succ.succ.succ, by
      funext i
      refine Fin.cases rfl (fun i => ?_) i
      refine Fin.cases rfl (fun i => ?_) i
      refine Fin.cases rfl (fun i => ?_) i
      rfl⟩
  cases a <;> cases b <;> cases c
  · exact sort33_chunk_fff z
  · exact sort33_chunk_fft z
  · exact sort33_chunk_ftf z
  · exact sort33_chunk_ftt z
  · exact sort33_chunk_tff z
  · exact sort33_chunk_tft z
  · exact sort33_chunk_ttf z
  · exact sort33_chunk_ttt z
theorem sort33_size : sort33.size = 50 := by decide +kernel

end SortVsCheck.NewUpper
