module

public import SortVsCheck.BlockTradeoff
public import SortVsCheck.TopBlockSplitRefute

/-!
# `TypedPlusUntyped` is false; lost classes split into dead, frontier and rest

* `not_typedPlusUntyped` (PROVED) from `not_topBlockSplit`.
* `dead_lost`: every dead gate is lost. `lost_split`: the lost gates are exactly the disjoint union
  of the dead gates, the frontier gates and the remaining lost gates (`restB`: lost, not dead,
  no dead gate input). So `|lost| = |dead| + |frontier| + |rest|`.
* `DeadFrontierRest` (OPEN): for some tie vector, in every derivation,
  `|dead| + |frontier| + |rest| ≥ 12`. By `lost_split` and `der_exact_loss` this is *equivalent* to
  `TopBlock2` (`topBlock2_iff_dfr`): it is the bookkeeping form, not a weaker statement. Finer
  splits must bound the three terms separately (data: total ≥ 13 everywhere, frontier can be 0).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

theorem not_typedPlusUntyped : ¬ TypedPlusUntyped :=
  fun h => not_topBlockSplit (topBlockSplit_of_tradeoff h)

noncomputable def lostB (w k : ℕ) (c0 c1 : Bool) (g : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter (lostGate (blk w c0 c1) g)

noncomputable def deadSetB (w k : ℕ) (c0 c1 : Bool) (g : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter (DeadB w c0 c1 g)

noncomputable def restB (w k : ℕ) (c0 c1 : Bool) (g U V : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter fun i => lostGate (blk w c0 c1) g i ∧ ¬ DeadB w c0 c1 g i ∧
    ¬ ∃ l < i, (U i = g l ∨ V i = g l) ∧ DeadB w c0 c1 g l

theorem dead_lost {w : ℕ} {c0 c1 : Bool} {g : ℕ → BF (2 * (w + 3))} {i : ℕ}
    (h : DeadB w c0 c1 g i) : lostGate (blk w c0 c1) g i := by
  obtain ⟨b, hb⟩ := h
  exact Or.inl (Or.inl ⟨b, hb⟩)

theorem lost_split {w k : ℕ} {T : Finset (BF (2 * (w + 3)))} {g U V : ℕ → BF (2 * (w + 3))}
    {op : ℕ → Bool → Bool → Bool} (D : Der T k g op U V) (c0 c1 : Bool) :
    (lostB w k c0 c1 g).card = (deadSetB w k c0 c1 g).card + (frontierB w k c0 c1 g U V).card +
      (restB w k c0 c1 g U V).card := by
  have e : lostB w k c0 c1 g = deadSetB w k c0 c1 g ∪ frontierB w k c0 c1 g U V ∪
      restB w k c0 c1 g U V := by
    ext i
    simp only [lostB, deadSetB, frontierB, restB, Finset.mem_union, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨hi, hl⟩
      by_cases hd : DeadB w c0 c1 g i
      · exact Or.inl (Or.inl ⟨hi, hd⟩)
      · by_cases hf : ∃ l < i, (U i = g l ∨ V i = g l) ∧ DeadB w c0 c1 g l
        · exact Or.inl (Or.inr ⟨hi, hd, hf⟩)
        · exact Or.inr ⟨hi, hl, hd, hf⟩
    · rintro ((⟨hi, hd⟩ | ⟨hi, hd, l, hli, hin, hl⟩) | ⟨hi, hl, -⟩)
      · exact ⟨hi, dead_lost hd⟩
      · exact ⟨hi, (blk_frontier_lost_untyped D c0 c1 hi hd hli hin hl).1⟩
      · exact ⟨hi, hl⟩
  rw [e, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rw [Finset.disjoint_left]; intro x hx hx'
    simp only [deadSetB, frontierB, Finset.mem_filter] at hx hx'
    exact hx'.2.1 hx.2
  · rw [Finset.disjoint_left]; intro x hx hx'
    simp only [deadSetB, frontierB, restB, Finset.mem_union, Finset.mem_filter] at hx hx'
    rcases hx with hx | hx
    · exact hx'.2.2.1 hx.2
    · exact hx'.2.2.2 hx.2.2

/-- **REFUTED (DeadFrontierRest)**, equivalent to `TopBlock2`, refuted by `not_deadFrontierRest`
(BlockRefuted.lean). Was: OPEN. -/
def DeadFrontierRest : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∃ c0 c1 : Bool, ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 3))), Der S k g op U V →
      12 ≤ (deadSetB w k c0 c1 g).card + (frontierB w k c0 c1 g U V).card +
        (restB w k c0 c1 g U V).card

theorem topBlock2_iff_dfr : TopBlock2 ↔ DeadFrontierRest := by
  constructor
  · intro H w S hS hW
    obtain ⟨c0, c1, h⟩ := H w S hS hW
    refine ⟨c0, c1, fun k g op U V D => ?_⟩
    have hex := der_exact_loss (blk w c0 c1) (blk_atom w c0 c1) D
    have hs := lost_split D c0 c1
    simp only [lostB] at hs
    omega
  · intro H w S hS hW
    obtain ⟨c0, c1, h⟩ := H w S hS hW
    refine ⟨c0, c1, ?_⟩
    obtain ⟨k, g, op, U, V, D⟩ := exists_der hS
    have hex := der_exact_loss (blk w c0 c1) (blk_atom w c0 c1) D
    have hs := lost_split D c0 c1
    have := h k g op U V D
    simp only [lostB] at hs
    omega

end SortVsCheck

#print axioms SortVsCheck.not_typedPlusUntyped
#print axioms SortVsCheck.topBlock2_iff_dfr
