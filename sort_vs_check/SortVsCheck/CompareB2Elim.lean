module

public import SortVsCheck.ComparatorU2

/-!
# B2 comparator elimination: the pieces that are proved

**This file does NOT prove `CmpLowerOpen (3 w - c0)`.** See `data/compare/elim_notes.md` for the
analysis (Paul substitution in the masked case, the sandwich family, the open configurations).

Proved here (affine substitution `a_top := b_top`): `Fn_subst_top`: substituting the top bit of key 0
by the top bit of key 1 turns the `(w+1)`-bit comparator into the `w`-bit comparator of the lower bits;
consequently the top bit of key 1 becomes inessential.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

namespace U2

/-- The lower `w` bits of both keys. -/
def tl (w : ℕ) (z : Fin (2 * (w + 1)) → Bool) : Fin (2 * w) → Bool :=
  ofKeys fun i j => key z i j.succ

/-- If the top bits of the two keys agree, `z` is `embc` of its lower bits. -/
theorem embc_tl (w : ℕ) (z : Fin (2 * (w + 1)) → Bool) (c : Bool)
    (h0 : z (pos 0 0) = c) (h1 : z (pos 1 0) = c) : embc c w (tl w z) = z := by
  apply ext_of_key
  intro i
  funext j
  show embc c w (tl w z) (pos i j) = z (pos i j)
  cases j using Fin.cases with
  | zero =>
    rw [embc_zero]
    fin_cases i
    · exact h0.symm
    · exact h1.symm
  | succ j =>
    rw [embc_succ]
    simp [tl]
    rfl

/-- **Affine substitution `a_top := b_top`.** -/
theorem Fn_subst_top (w : ℕ) (z : Fin (2 * (w + 1)) → Bool) :
    Fn (w + 1) (upd (pos 0 0 : Fin (2 * (w + 1))) (z (pos 1 0)) z) = Fn w (tl w z) := by
  have hz : embc (z (pos 1 0)) w (tl w (upd (pos 0 0 : Fin (2 * (w + 1))) (z (pos 1 0)) z)) =
      upd (pos 0 0 : Fin (2 * (w + 1))) (z (pos 1 0)) z := by
    apply embc_tl
    · simp
    · rw [upd_ne (pos_top_ne w)]
  have htl : tl w (upd (pos 0 0 : Fin (2 * (w + 1))) (z (pos 1 0)) z) = tl w z := by
    funext p
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    simp only [tl, ofKeys_pos, key]
    rw [upd_ne]
    intro h
    have := (pos_injective h).2
    exact Fin.succ_ne_zero _ this
  have := congrFun (Fn_embc (z (pos 1 0)) w) (tl w (upd (pos 0 0 : Fin (2 * (w + 1))) (z (pos 1 0)) z))
  simp only [precomp] at this
  rw [hz, htl] at this
  exact this

/-- After `a_top := b_top`, the top bit of key 1 is inessential. -/
theorem Fn_subst_top_indep (w : ℕ) (z : Fin (2 * (w + 1)) → Bool) (c : Bool) :
    Fn (w + 1) (upd (pos 0 0 : Fin (2 * (w + 1))) ((upd (pos 1 0 : Fin (2 * (w + 1))) c z) (pos 1 0))
      (upd (pos 1 0 : Fin (2 * (w + 1))) c z)) = Fn (w + 1) (upd (pos 0 0 : Fin (2 * (w + 1))) (z (pos 1 0)) z) := by
  rw [Fn_subst_top, Fn_subst_top]
  congr 1
  funext p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  simp only [tl, ofKeys_pos, key]
  rw [upd_ne]
  intro h
  have := pos_injective h
  exact Fin.succ_ne_zero _ this.2

end U2

end SortVsCheck
