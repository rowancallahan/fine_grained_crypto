import SortVsCheck
open SortVsCheck Theta
open scoped Classical
namespace Frontier

variable {w k : ℕ} {S : Finset (BF (2 * (w + 3)))} {g U V : ℕ → BF (2 * (w + 3))}
  {op : ℕ → Bool → Bool → Bool}

/-- gates constant on the block cube. -/
noncomputable def deadSet (w k : ℕ) (c0 c1 : Bool) (g : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter fun i => DeadB w c0 c1 g i

/-- boundary: live gates with an input (dead gate or block literal) constant on the block cube. -/
noncomputable def bdry (w k : ℕ) (c0 c1 : Bool) (g U V : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter fun i => ¬ DeadB w c0 c1 g i ∧
    ((∃ b, precomp (blk w c0 c1) (U i) = fun _ => b) ∨ ∃ b, precomp (blk w c0 c1) (V i) = fun _ => b)

/-- **Corrected split (inequality).** dead + boundary ≤ block loss, in every derivation. -/
theorem dead_bdry_le (D : Der S k g op U V) (c0 c1 : Bool) :
    N (S.image (precomp (blk w c0 c1))) + ((deadSet w k c0 c1 g).card + (bdry w k c0 c1 g U V).card)
      ≤ N S := by
  have hex := der_exact_loss (blk w c0 c1) (blk_atom w c0 c1) D
  have hsub : deadSet w k c0 c1 g ∪ bdry w k c0 c1 g U V ⊆
      (Finset.range k).filter (lostGate (blk w c0 c1) g) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hr, Or.inl (Or.inl hd)⟩
    · obtain ⟨hr, -, hc⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hr,
        lost_of_const_input _ (blk_atom w c0 c1) D (Finset.mem_range.mp hr) hc⟩
  have hdisj : Disjoint (deadSet w k c0 c1 g) (bdry w k c0 c1 g U V) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_filter.mp hx').2.1 (Finset.mem_filter.mp hx).2
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

/-- The old split is dominated: typed lost and frontier gates are dead or boundary. -/
theorem typed_frontier_sub (c0 c1 : Bool) :
    typedLost w k c0 c1 g U V ∪ frontierB w k c0 c1 g U V ⊆
      deadSet w k c0 c1 g ∪ bdry w k c0 c1 g U V := by
  intro x hx
  by_cases hd : DeadB w c0 c1 g x
  · have hr : x ∈ Finset.range k := by
      rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_filter.mp h).1
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hd⟩)
  · refine Finset.mem_union_right _ ?_
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hr, -, ht⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hr, hd, ?_⟩
      rcases ht with ⟨r, l, hl, hn⟩ | ⟨r, l, b, hl, hn⟩ | ⟨r, s, l, l', hl, hl', hn⟩
      · exact absurd (norm_dead _ hn (out_blk_const w c0 c1 r l hl)) hd
      · obtain ⟨a, ha⟩ := lit_blk_const w c0 c1 r l hl
        have hlit : ∃ c, precomp (blk w c0 c1) (fun z => xor b (litBk w r l z)) = fun _ => c :=
          ⟨xor b a, funext fun y => by have := congrFun ha y; simp only [precomp] at this ⊢; rw [this]⟩
        rcases hn with h | h
        · exact Or.inl (h ▸ hlit)
        · exact Or.inr (h ▸ hlit)
      · exact absurd (norm_dead _ hn (swapB_dead w c0 c1 r s l l' hl hl')) hd
    · obtain ⟨hr, -, l, -, hin, hl⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hr, hd, ?_⟩
      rcases hin with h | h
      · exact Or.inl (h ▸ hl)
      · exact Or.inr (h ▸ hl)

/-- Corrected reduction target (NOT a theorem on data: one 19-gate width-3 circuit has 11). -/
def DeadBoundary12 : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∃ c0 c1 : Bool, ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 3))), Der S k g op U V →
      12 ≤ (deadSet w k c0 c1 g).card + (bdry w k c0 c1 g U V).card

theorem topBlock2_of_deadBoundary (H : DeadBoundary12) : TopBlock2 := by
  intro w S hS hW
  obtain ⟨c0, c1, h⟩ := H w S hS hW
  obtain ⟨k, g, op, U, V, D⟩ := exists_der hS
  have := h k g op U V D
  have := dead_bdry_le D c0 c1
  exact ⟨c0, c1, by omega⟩

end Frontier
#print axioms Frontier.dead_bdry_le
#print axioms Frontier.typed_frontier_sub
#print axioms Frontier.topBlock2_of_deadBoundary
