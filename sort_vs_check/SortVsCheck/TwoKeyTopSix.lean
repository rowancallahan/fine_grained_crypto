module

public import SortVsCheck.O2At

/-!
# Two-key slope six from the top (open premises, proved consequences)

`TwoKeyTopSix`: for two keys of width `w+2 ≥ 4`, some tie of the top pair removes at least
six classes. The tie `a_top = b_top = 0` is `precomp (emb0 (w+1))`; the tie at `1` is taken on
the dual family (`dual` preserves `N` and the sorter wires), so its residual is
`(S.image dual).image (precomp (emb0 (w+1)))`. Either residual contains the width-`(w+1)` sorter.

`TwoKeySeed16 := SortFamBound 2 3 16`.

Both are OPEN; they appear only as hypotheses.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- **REFUTED:** `SortVsCheck.CircTest.not_twoKeyTopSix` (TopSixRefute.lean), from a 28-gate width-4 sorter whose top tie loses exactly 5 at both values. Kept for reference; do not use. -/
def TwoKeyTopSix : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    N (S.image (precomp (emb0 (w + 1)))) + 6 ≤ N S ∨
      N ((S.image dual).image (precomp (emb0 (w + 1)))) + 6 ≤ N S

def TwoKeySeed16 : Prop := SortFamBound 2 3 16

theorem sort2_dual_wires {m : ℕ} {S : Finset (BF (2 * m))}
    (wires : ∀ p, IsWire S (fun z => sort2 m z p)) :
    ∀ p, IsWire (S.image dual) (fun z => sort2 m z p) := by
  intro p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  have e := dualSort_wire (n := 2) (w := m) (sort2 m) i j
  rw [(isSort_sort2 m).dualSort.eq_sort2] at e
  rw [e]
  exact isWire_dual (wires _)

theorem sort2_emb0_wires {w : ℕ} {S : Finset (BF (2 * (w + 2)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    ∀ p, IsWire (S.image (precomp (emb0 (w + 1)))) (fun z => sort2 (w + 1) z p) := by
  intro p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  have e : (fun z => sort2 (w + 1) z (pos i j)) =
      precomp (emb0 (w + 1)) (fun z => sort2 (w + 2) z (pos i j.succ)) := by
    funext z; exact (sort2_emb0 (w + 1) z i j).symm
  rw [e]
  exact isWire_cmp _ (emb0_atom (w + 1)) (hW _)

/-- One top-six step at the family level. -/
theorem twoKeyN_six_step (H : TwoKeyTopSix) {w B : ℕ} (hw : 2 ≤ w) (h : TwoKeyN (w + 1) B) :
    TwoKeyN (w + 2) (B + 6) := by
  intro S hS hW
  rcases H w hw S hS hW with h0 | h1
  · have := h _ (sl_cmp _ (emb0_atom (w + 1)) hS) (sort2_emb0_wires hW)
    omega
  · have := h _ (sl_cmp _ (emb0_atom (w + 1)) (sl_dual hS))
      (sort2_emb0_wires (sort2_dual_wires hW))
    omega

/-- **Slope six with seed sixteen.** -/
theorem sortFamBound_two_six (H : TwoKeyTopSix) (h16 : TwoKeySeed16) :
    ∀ m, 3 ≤ m → SortFamBound 2 m (6 * m - 2) := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = 3 + k := ⟨m - 3, by omega⟩
  induction k with
  | zero => exact h16
  | succ k ih =>
    have hk := twoKeyN_iff.mp (ih (by omega))
    have hk' : TwoKeyN ((1 + k) + 2) (6 * (3 + k) - 2) := by
      rwa [show 1 + k + 2 = 3 + k by omega]
    have := twoKeyN_six_step H (w := 1 + k + 1) (by omega)
      (by rwa [show 1 + k + 1 + 1 = 1 + k + 2 by omega])
    rw [show 1 + k + 1 + 2 = 3 + (k + 1) by omega,
      show 6 * (3 + k) - 2 + 6 = 6 * (3 + (k + 1)) - 2 by omega] at this
    exact twoKeyN_iff.mpr this

/-- **Composition:** the two open two-key premises separate three keys at every width. -/
theorem strictSeparation_three_of_twoKeyTopSix (H : TwoKeyTopSix) (h16 : TwoKeySeed16)
    {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_twoKey_six
    (fun m hm => sortFamBound_two_six H h16 m (by omega)) hW

end SortVsCheck

#print axioms SortVsCheck.sortFamBound_two_six
#print axioms SortVsCheck.strictSeparation_three_of_twoKeyTopSix
