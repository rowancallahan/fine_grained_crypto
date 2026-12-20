module

public import SortVsCheck.CompareProps
public import SortVsCheck.CheckerLower
public import SortVsCheck.MuxBound

/-!
# `k` disjoint comparisons: what is proved, and what is open

`ComputesDisjLE k w C`: `C` has `k * (2 * w)` inputs (`2k` keys of `w` bits; block `r` is keys
`2r, 2r+1` in the repo layout, via `pos r`), `k` outputs, and output `r` is `[a_r ≤ b_r]` of block
`r`.  The blocks are disjoint.

## Proved (all FROM INPUT SUPPORT; NOT a structural no-sharing result)

* `disjLE_size_add_ge`: `k * (2 * w) ≤ size + k` (every input bit of every block is essential,
  `sortedKeys_essential`, and `inputSupport_card_le`).
* `disjLE_size_ge`: `k * (2 * w - 1) ≤ size`; `two_disjLE_size_ge`: `2 * (2 * w - 1) ≤ size`.
  This is `k * CMP_proved(w)` (`CMP_proved = 2w - 1`, `cmpLowerOpen_two_mul_sub_one`), with
  `c = 0`.  It carries no information beyond the single-comparison input-support bound.
* `cmpDirectSumAt_proved`: `CmpDirectSumOpen`'s conclusion is true for every `L ≤ 2w - 1`.
* Monotonicity in `c`, and the arithmetic `mixed_to_direct_of_le`.

## Open (named Props, not proved)

* `CmpDirectSumOpen c` / `CmpDirectSumOpenK c k`: relative to an arbitrary lower bound `L` for one
  comparison, two (`k`) disjoint comparisons need `2 L - c` (`k L - k c`).  False for arbitrary
  functions (Uhlig, Paul), so any proof must use comparison structure.
* `DisjKillOpen κ`: restricting the second comparison to constants yields a circuit for the first
  that is smaller by `κ w` gates.  `mixed_of_kill`: it gives `size ≥ L + κ w` for every `L`.
  With `κ w = 2w - 1` this is the mixed bound "`CMP_true + CMP_proved`" (`MixedDirectSumOpen`).
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- Block `r` of an input with `k` blocks of two `w`-bit keys. -/
def blockOf {k w : ℕ} (z : Fin (k * (2 * w)) → Bool) (r : Fin k) : Fin (2 * w) → Bool :=
  fun j => z (pos r j)

/-- Output `r` of `C` is `[a ≤ b]` of block `r`. -/
def ComputesDisjLE (k w : ℕ) (C : Circuit (fullSignature 2 Bool) (k * (2 * w)) k) : Prop :=
  ∀ z r, C.eval B2 z r = LE w (blockOf z r)

/-- The input with block `r` equal to `x` and every other block zero. -/
def embedBlock {k w : ℕ} (r : Fin k) (x : Fin (2 * w) → Bool) : Fin (k * (2 * w)) → Bool :=
  ofKeys fun t j => if t = r then x j else false

theorem blockOf_embedBlock {k w : ℕ} (r : Fin k) (x : Fin (2 * w) → Bool) :
    blockOf (embedBlock r x) r = x := by
  funext j; simp [blockOf, embedBlock, ofKeys_pos]

theorem LE_ne_of_sorted {w : ℕ} {x y : Fin (2 * w) → Bool} (h : ¬(SortedKeys x ↔ SortedKeys y)) :
    LE w x ≠ LE w y := by
  intro he
  apply h
  rw [sortedKeys_two_iff, sortedKeys_two_iff]
  exact decide_eq_decide.1 he

/-- Every input bit of every block is read (is in the input support). -/
theorem disjLE_reads {k w : ℕ} {C : Circuit (fullSignature 2 Bool) (k * (2 * w)) k}
    (hC : ComputesDisjLE k w C) (r : Fin k) (j : Fin (2 * w)) : pos r j ∈ C.inputSupport := by
  classical
  by_contra hn
  obtain ⟨x, y, hxy, hne⟩ := sortedKeys_essential (n := 2) (w := w) le_rfl j
  have hev : C.eval B2 (embedBlock r x) = C.eval B2 (embedBlock r y) := by
    refine C.dependsOn_eval B2 fun q hq => ?_
    obtain ⟨t, j', rfl⟩ := pos_surjective q
    simp only [embedBlock, ofKeys_pos]
    by_cases ht : t = r
    · subst ht
      have : j' ≠ j := fun e => hn (e ▸ hq)
      simp [hxy j' this]
    · simp [ht]
  have := congrFun hev r
  rw [hC, hC, blockOf_embedBlock, blockOf_embedBlock] at this
  exact LE_ne_of_sorted hne this

/-- **From input support only.** `k` disjoint comparisons: `k * (2w) ≤ size + k`. -/
theorem disjLE_size_add_ge {k w : ℕ} {C : Circuit (fullSignature 2 Bool) (k * (2 * w)) k}
    (hC : ComputesDisjLE k w C) : k * (2 * w) ≤ C.size + k := by
  classical
  have hsub : (Finset.univ : Finset (Fin (k * (2 * w)))) ⊆ C.inputSupport := by
    intro q _
    obtain ⟨r, j, rfl⟩ := pos_surjective q
    exact disjLE_reads hC r j
  have := (Finset.card_le_card hsub).trans (inputSupport_card_le C)
  simpa using this

/-- **From input support only (`c = 0`).** `k` disjoint comparisons need `k * (2w - 1)` gates:
this is `k * CMP_proved(w)`, not a no-sharing theorem. -/
theorem disjLE_size_ge {k w : ℕ} {C : Circuit (fullSignature 2 Bool) (k * (2 * w)) k}
    (hC : ComputesDisjLE k w C) : k * (2 * w - 1) ≤ C.size := by
  have h := disjLE_size_add_ge hC
  rcases w with _ | w
  · simp
  · have e : 2 * (w + 1) = (2 * (w + 1) - 1) + 1 := by omega
    have : k * (2 * (w + 1)) = k * (2 * (w + 1) - 1) + k := by
      conv_lhs => rw [e]
      exact Nat.mul_succ _ _
    omega

/-- Two disjoint comparisons (four keys): `2 * (2w - 1) ≤ size`, from input support. -/
theorem two_disjLE_size_ge {w : ℕ} {C : Circuit (fullSignature 2 Bool) (2 * (2 * w)) 2}
    (hC : ComputesDisjLE 2 w C) : 2 * (2 * w - 1) ≤ C.size :=
  disjLE_size_ge hC

/-- **OPEN (direct sum, relative to any single-comparison bound).** -/
def CmpDirectSumOpen (c : ℕ) : Prop :=
  ∀ (w L : ℕ),
    (∀ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesLE w C → L ≤ C.size) →
    ∀ C : Circuit (fullSignature 2 Bool) (2 * (2 * w)) 2, ComputesDisjLE 2 w C →
      2 * L - c ≤ C.size

/-- **OPEN**, `k` disjoint comparisons: `k * L - k * c`. -/
def CmpDirectSumOpenK (c k : ℕ) : Prop :=
  ∀ (w L : ℕ),
    (∀ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesLE w C → L ≤ C.size) →
    ∀ C : Circuit (fullSignature 2 Bool) (k * (2 * w)) k, ComputesDisjLE k w C →
      k * L - k * c ≤ C.size

theorem cmpDirectSumOpen_mono {c c' : ℕ} (h : c ≤ c') (H : CmpDirectSumOpen c) :
    CmpDirectSumOpen c' := fun w L hL C hC =>
  (Nat.sub_le_sub_left h _).trans (H w L hL C hC)

theorem cmpDirectSumOpenK_mono {c c' k : ℕ} (h : c ≤ c') (H : CmpDirectSumOpenK c k) :
    CmpDirectSumOpenK c' k := fun w L hL C hC =>
  (Nat.sub_le_sub_left (Nat.mul_le_mul_left k h) _).trans (H w L hL C hC)

/-- The conclusion of `CmpDirectSumOpen 0` holds for every `L ≤ 2w - 1` (input support). -/
theorem cmpDirectSumAt_proved {w L : ℕ} (hL : L ≤ 2 * w - 1)
    (C : Circuit (fullSignature 2 Bool) (2 * (2 * w)) 2) (hC : ComputesDisjLE 2 w C) :
    2 * L - 0 ≤ C.size := by
  have := two_disjLE_size_ge hC
  omega

theorem cmpDirectSumAtK_proved {k w L : ℕ} (hL : L ≤ 2 * w - 1)
    (C : Circuit (fullSignature 2 Bool) (k * (2 * w)) k) (hC : ComputesDisjLE k w C) :
    k * L - k * 0 ≤ C.size := by
  have := disjLE_size_ge hC
  have := Nat.mul_le_mul_left k hL
  omega

/-- **OPEN (structural kill).** Fixing the bits of the second comparison to constants leaves a
circuit for the first that is smaller by `κ w` gates. -/
def DisjKillOpen (κ : ℕ → ℕ) : Prop :=
  ∀ (w : ℕ) (C : Circuit (fullSignature 2 Bool) (2 * (2 * w)) 2), ComputesDisjLE 2 w C →
    ∃ C' : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesLE w C' ∧ C'.size + κ w ≤ C.size

/-- A kill bound gives `size ≥ L + κ w` for any single-comparison bound `L`. -/
theorem mixed_of_kill {κ : ℕ → ℕ} (hk : DisjKillOpen κ) {w L : ℕ}
    (hL : ∀ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesLE w C → L ≤ C.size)
    (C : Circuit (fullSignature 2 Bool) (2 * (2 * w)) 2) (hC : ComputesDisjLE 2 w C) :
    L + κ w ≤ C.size := by
  obtain ⟨C', h1, h2⟩ := hk w C hC
  have := hL C' h1
  omega

/-- **OPEN**: the mixed bound `CMP_true + CMP_proved`, up to `c`. -/
def MixedDirectSumOpen (c : ℕ) : Prop :=
  ∀ (w L : ℕ),
    (∀ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesLE w C → L ≤ C.size) →
    ∀ C : Circuit (fullSignature 2 Bool) (2 * (2 * w)) 2, ComputesDisjLE 2 w C →
      L + (2 * w - 1) - c ≤ C.size

theorem mixedDirectSumOpen_of_kill {κ : ℕ → ℕ} (hk : DisjKillOpen κ)
    (hκ : ∀ w, 2 * w - 1 ≤ κ w) : MixedDirectSumOpen 0 := fun w L hL C hC => by
  have := mixed_of_kill hk hL C hC
  have := hκ w
  omega

/-- Arithmetic: if `L ≤ 4w - 3` (the conjectured exact single value), the mixed bound is a direct
sum with `c' = c + 2w - 2` (growing with `w`). -/
theorem mixed_to_direct_of_le {c w L : ℕ} (hL : L ≤ 4 * w - 3) (hw : 1 ≤ w) {s : ℕ}
    (h : L + (2 * w - 1) - c ≤ s) : 2 * L - (c + (2 * w - 2)) ≤ s := by
  omega

#print axioms disjLE_size_add_ge
#print axioms disjLE_size_ge
#print axioms two_disjLE_size_ge
#print axioms mixed_of_kill

end SortVsCheck
