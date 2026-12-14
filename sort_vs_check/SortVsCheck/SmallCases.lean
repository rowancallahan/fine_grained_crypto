module

public import SortVsCheck.Defs

/-!
# Small cases: explicit `B₂` circuits for sorting and checking

Each circuit below was produced by a computer search (SAT encoding of "there is a `B₂` circuit with
`s` gates computing these outputs", Kojevnikov–Kulikov–Yaroslavtsev / Knuth style, solved with
CaDiCaL / Kissat) or by a hand construction, and is verified here by `decide +kernel`.

Only correctness and size are proved in Lean. Minimality is **not** proved here; the doc comment of
each circuit records what the external search established.
-/

@[expose] public section

namespace SortVsCheck.SmallCases
open Cslib.Circuits SortVsCheck

/-- A `B₂` gate applying `f` to wires `a` and `b`. -/
def g2 {n s : ℕ} (f : Bool → Bool → Bool) (a b : Wire n s) : Line (fullSignature 2 Bool) n s :=
  ⟨.fn fun v => f (v 0) (v 1), fun k => if k.val = 0 then a else b⟩

/-- test -/
def check22 : Circuit (fullSignature 2 Bool) (2 * 2) 1 :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => a && !b) (.input ⟨0, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨0, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨1, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => !a && b) (.gate ⟨1, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => !(a || b)) (.gate ⟨0, by decide⟩) (.gate ⟨3, by decide⟩)),
    fun _ => (.gate ⟨4, by decide⟩)⟩

theorem check22_correct : ChecksSorted B2 check22 := by decide +kernel
theorem check22_size : check22.size = 5 := by decide +kernel

/-- test -/
def check41 : Circuit (fullSignature 2 Bool) (4 * 1) 1 :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => a != b) (.input ⟨1, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨2, by decide⟩) (.gate ⟨0, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨0, by decide⟩) (.gate ⟨1, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨1, by decide⟩) (.gate ⟨1, by decide⟩))
    |>.gate (g2 (fun a b => !(a || b)) (.gate ⟨2, by decide⟩) (.gate ⟨3, by decide⟩)),
    fun _ => (.gate ⟨4, by decide⟩)⟩

theorem check41_correct : ChecksSorted B2 check41 := by decide +kernel
theorem check41_size : check41.size = 5 := by decide +kernel

/-- test -/
def check51 : Circuit (fullSignature 2 Bool) (5 * 1) 1 :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => a != b) (.input ⟨0, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.input ⟨2, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.input ⟨3, by decide⟩) (.input ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨1, by decide⟩) (.gate ⟨0, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.gate ⟨1, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨0, by decide⟩) (.gate ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => !(a || b)) (.gate ⟨4, by decide⟩) (.gate ⟨5, by decide⟩)),
    fun _ => (.gate ⟨6, by decide⟩)⟩

theorem check51_correct : ChecksSorted B2 check51 := by decide +kernel
theorem check51_size : check51.size = 7 := by decide +kernel

/-- test -/
def sort22 : Circuit (fullSignature 2 Bool) (2 * 2) (2 * 2) :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => a || b) (.input ⟨0, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨1, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨0, by decide⟩) (.gate ⟨0, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨1, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨2, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨0, by decide⟩) (.gate ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨3, by decide⟩) (.gate ⟨5, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨3, by decide⟩) (.gate ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨1, by decide⟩) (.gate ⟨7, by decide⟩)),
    fun k =>
      if k.val = 0 then (.gate ⟨4, by decide⟩) else
      if k.val = 1 then (.gate ⟨8, by decide⟩) else
      if k.val = 2 then (.gate ⟨0, by decide⟩) else
      (.gate ⟨7, by decide⟩)⟩

theorem sort22_correct : Sorts B2 sort22 := by decide +kernel
theorem sort22_size : sort22.size = 9 := by decide +kernel

/-- test -/
def sort31 : Circuit (fullSignature 2 Bool) (3 * 1) (3 * 1) :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => a && b) (.input ⟨1, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.input ⟨1, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.input ⟨0, by decide⟩) (.gate ⟨1, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.input ⟨0, by decide⟩) (.gate ⟨1, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨0, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨0, by decide⟩) (.gate ⟨2, by decide⟩)),
    fun k =>
      if k.val = 0 then (.gate ⟨4, by decide⟩) else
      if k.val = 1 then (.gate ⟨5, by decide⟩) else
      (.gate ⟨3, by decide⟩)⟩

theorem sort31_correct : Sorts B2 sort31 := by decide +kernel
theorem sort31_size : sort31.size = 6 := by decide +kernel

/-- test -/
def sort41 : Circuit (fullSignature 2 Bool) (4 * 1) (4 * 1) :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => a && b) (.input ⟨0, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.input ⟨0, by decide⟩) (.input ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.input ⟨1, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.input ⟨1, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨0, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨0, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨1, by decide⟩) (.gate ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨1, by decide⟩) (.gate ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨5, by decide⟩) (.gate ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨5, by decide⟩) (.gate ⟨6, by decide⟩)),
    fun k =>
      if k.val = 0 then (.gate ⟨4, by decide⟩) else
      if k.val = 1 then (.gate ⟨8, by decide⟩) else
      if k.val = 2 then (.gate ⟨9, by decide⟩) else
      (.gate ⟨7, by decide⟩)⟩

theorem sort41_correct : Sorts B2 sort41 := by decide +kernel
theorem sort41_size : sort41.size = 10 := by decide +kernel

/-- SAT-found 10-gate checker for three 2-bit keys (the generic construction uses 11). -/
def check32 : Circuit (fullSignature 2 Bool) (3 * 2) 1 :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => a && !b) (.input ⟨1, by decide⟩) (.input ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨3, by decide⟩) (.input ⟨5, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨2, by decide⟩) (.gate ⟨0, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.input ⟨2, by decide⟩) (.gate ⟨1, by decide⟩))
    |>.gate (g2 (fun a b => a && !b) (.input ⟨0, by decide⟩) (.gate ⟨2, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.gate ⟨2, by decide⟩) (.gate ⟨3, by decide⟩))
    |>.gate (g2 (fun a b => a || b) (.input ⟨4, by decide⟩) (.gate ⟨4, by decide⟩))
    |>.gate (g2 (fun a b => a != b) (.gate ⟨4, by decide⟩) (.gate ⟨5, by decide⟩))
    |>.gate (g2 (fun a b => a && b) (.gate ⟨3, by decide⟩) (.gate ⟨6, by decide⟩))
    |>.gate (g2 (fun a b => a == b) (.gate ⟨7, by decide⟩) (.gate ⟨8, by decide⟩)),
    fun _ => (.gate ⟨9, by decide⟩)⟩

theorem check32_correct : ChecksSorted B2 check32 := by decide +kernel
theorem check32_size : check32.size = 10 := by decide +kernel

end SortVsCheck.SmallCases
