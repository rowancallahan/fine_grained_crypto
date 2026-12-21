module

public import SortVsCheck.BlockSeq
public import SortVsCheck.BlockMask

/-!
# `MidSeq 5`: the hidden level 1 and the extra block losses

Width `w + 3`. Tie level 1 at `c1` first (residual `R1`), then level 0 at `c0`; the composite is the
block tie `blk w c0 c1` (`blk_comm`). In one derivation of `S`:
`L1` = gates lost under the level-1 tie, `LB` = gates lost under the block tie.

PROVED:
* `lost_mono`: `L1 ⊆ LB` (a gate lost under the first tie stays lost under the block tie).
* `extra_card`: `|LB \ L1| + N(blk residual) = N(R1)`: the *extra* block losses are exactly the
  second (top) tie's loss on `R1`.
* `midSeq5_of_extra : Hidden5Extra → MidSeq 5`.

Note: by `extra_card`, `Hidden5Extra` is *equivalent* to `MidSeq 5` (the extra set has exactly
the second tie's loss); its value is the gate-level form, in which the mechanism statements of
BlockMask.lean place gates (`masks_extra`).

OPEN: `Hidden5Extra`: if the level-1 tie at `c1` loses exactly 5, some `c0` gives at least 7 extra
block losses (gates not lost under the level-1 tie but lost under the block tie). Data (coordinator,
5,435 circuits): given level-1 loss 5, the second tie loses `≥ 9`.
Sources of extra losses that the mechanism statements name (not yet counted with distinctness):
the two level-0 outputs (dead under the block tie), the level-0 readers, and the masks of the
level-1 readers (`HiddenTopMaskColl`: lost under every block tie, and by hypothesis not in `L1`).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

variable {w : ℕ}

/-- The level-1 tie followed by the level-0 tie is the block tie (as composition). -/
theorem precomp_blk' (c0 c1 : Bool) (f : BF (2 * (w + 3))) :
    precomp (blk w c0 c1) f = precomp (embIns (w + 1) c0 0) (precomp (embIns (w + 2) c1 1) f) := by
  funext y; simp only [precomp]; rw [blk_comm]

theorem lost_mono {g : ℕ → BF (2 * (w + 3))} (c0 c1 : Bool) {i : ℕ}
    (h : lostGate (embIns (w + 2) c1 1) g i) : lostGate (blk w c0 c1) g i := by
  have e2 := embIns_atom (w + 1) c0 0
  rcases h with t | ⟨l, hl, hnt, heq⟩
  · exact Or.inl (by rw [precomp_blk']; exact triv_cmp _ e2 t)
  · have heq' : norm (precomp (blk w c0 c1) (g l)) = norm (precomp (blk w c0 c1) (g i)) := by
      rw [precomp_blk', precomp_blk']; exact cmp_congr _ heq
    by_cases ht : Triv (precomp (blk w c0 c1) (g l))
    · exact Or.inl ((triv_congr heq').mp ht)
    · exact Or.inr ⟨l, hl, ht, heq'⟩

noncomputable def L1set (k : ℕ) (c1 : Bool) (g : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter (lostGate (embIns (w + 2) c1 1) g)

noncomputable def LBset (k : ℕ) (c0 c1 : Bool) (g : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter (lostGate (blk w c0 c1) g)

theorem extra_card {S : Finset (BF (2 * (w + 3)))} {k : ℕ} {g U V : ℕ → BF (2 * (w + 3))}
    {op : ℕ → Bool → Bool → Bool} (D : Der S k g op U V) (c0 c1 : Bool) :
    (LBset k c0 c1 g \ L1set k c1 g).card + N (S.image (precomp (blk w c0 c1))) =
      N (S.image (precomp (embIns (w + 2) c1 1))) := by
  have h1 := der_exact_loss (embIns (w + 2) c1 1) (embIns_atom _ _ _) D
  have h2 := der_exact_loss (blk w c0 c1) (blk_atom w c0 c1) D
  have hsub : L1set k c1 g ⊆ LBset k c0 c1 g := by
    intro x hx
    obtain ⟨hr, hl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hr, lost_mono c0 c1 hl⟩
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  simp only [L1set, LBset] at hc h1 h2 ⊢
  omega

/-- **OPEN (Hidden5Extra)**, equivalent to `MidSeq 5`. MOOT: its only use, `topBlock2_of_midSeq`, has a
refuted conclusion (`not_topBlock2`) and refuted premises (`not_midSeq6`, `not_midSeq7`). -/
def Hidden5Extra : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∀ c1 : Bool, N (S.image (precomp (embIns (w + 2) c1 1))) + 5 = N S →
      ∃ c0 : Bool, ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool)
        (U V : ℕ → BF (2 * (w + 3))), Der S k g op U V →
        7 ≤ (LBset k c0 c1 g \ L1set k c1 g).card

theorem midSeq5_of_extra (H : Hidden5Extra) : MidSeq 5 := by
  intro w S hS hW c1 h5
  obtain ⟨c0, h⟩ := H w S hS hW c1 h5
  refine ⟨c0, ?_⟩
  obtain ⟨k, g, op, U, V, D⟩ := exists_der hS
  have := h k g op U V D
  have := extra_card D c0 c1
  omega

/-- Under `HiddenTopMaskColl`, every surviving mask of a level-1 reader of a hidden level 1 is an
extra block loss. -/
theorem masks_extra (H : HiddenTopMaskColl) {S : Finset (BF (2 * (w + 3)))} (hS : SortFam (w + 1) S)
    {k : ℕ} {g U V : ℕ → BF (2 * (w + 3))} {op : ℕ → Bool → Bool → Bool} (D : Der S k g op U V)
    {c1 : Bool} (h5 : N (S.image (precomp (embIns (w + 2) c1 1))) + 5 = N S) (c0 : Bool)
    {t l : ℕ} (ht : t < k) (hl : l < k) (hm : MaskOf g U V t l)
    (hn : l ∉ Lost (w := w + 1) (k := k) g 1 c1) :
    l ∈ LBset k c0 c1 g \ L1set k c1 g := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,
    H w S hS k g op U V D c1 h5 t l ht hl hm hn c0⟩, ?_⟩
  exact hn

end SortVsCheck

#print axioms SortVsCheck.masks_extra
#print axioms SortVsCheck.extra_card
#print axioms SortVsCheck.midSeq5_of_extra
