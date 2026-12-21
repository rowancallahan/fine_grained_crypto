import SortVsCheck

/-!
# Top block of two: single-tie lost sets, their overlap, and the joint part (trade-off form)

PROVED here (no sorry / axiom / native_decide):
* `blk_comm`: the block tie is also "tie level 1 first, then level 0".
* `lost_comp`: a gate lost under an atom substitution `e1` is lost under `e1 ∘ e2`.
* `lost0_sub`, `lost1_sub`: gates lost under the single tie at level 0 (value `c0`) or at level 1
  (value `c1`) are lost under the block tie.
* `block_loss_eq`: `N(residual) + |L0 ∪ L1| + |J| = N S`, hence
  `block_loss_tradeoff`: `N(residual) + |L0| + |L1| + |J| = N S + |L0 ∩ L1|`.
* `topBlock2_iff_overlapPaid : TopBlock2 ↔ OverlapPaid`.
* `topBlock2_of_five_coincidence : TopFive01 → CoincidencePaid → TopBlock2`.
* `cross_gate`, `reader_of_dead_joint`, `survivor_inputs_live`: mechanism lemmas (who is in `L0 ∩ L1`, who is in `J`).
-/

namespace SortVsCheck
open scoped Classical
open Theta

theorem blk_comm (w : ℕ) (c0 c1 : Bool) (y : Fin (2 * (w + 1)) → Bool) :
    blk w c0 c1 y = embIns (w + 2) c1 1 (embIns (w + 1) c0 0 y) := by
  funext p
  obtain ⟨r, l, rfl⟩ := pos_surjective p
  cases l using Fin.succAboveCases (0 : Fin (w + 3)) with
  | x =>
    rw [blk_val0]
    have h : (0 : Fin (w + 3)) = (1 : Fin (w + 3)).succAbove 0 := by ext; simp [Fin.succAbove]
    rw [h, embIns_succAbove, embIns_same]
  | p k =>
    cases k using Fin.succAboveCases (0 : Fin (w + 2)) with
    | x =>
      have h : (0 : Fin (w + 3)).succAbove 0 = 1 := by ext; simp [Fin.succAbove]
      rw [h, blk_val1, embIns_same]
    | p k' =>
      have h : (0 : Fin (w + 3)).succAbove ((0 : Fin (w + 2)).succAbove k') =
          (1 : Fin (w + 3)).succAbove ((0 : Fin (w + 2)).succAbove k') := by
        ext; simp [Fin.succAbove, Fin.lt_def]
      simp only [blk]
      rw [embIns_succAbove, embIns_succAbove, h, embIns_succAbove, embIns_succAbove]

theorem norm_precomp {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) {f h : BF m}
    (hn : norm f = norm h) : norm (precomp e f) = norm (precomp e h) := by
  have key : f = h ∨ f = fun x => !h x := by
    rcases norm_cases f with a | a <;> rcases norm_cases h with b | b <;> rw [a, b] at hn
    · exact Or.inl hn
    · exact Or.inr hn
    · exact Or.inr (funext fun x => by have := congrFun hn x; simpa using congrArg (!·) this)
    · exact Or.inl (funext fun x => by have := congrFun hn x; simpa using this)
  rcases key with rfl | rfl
  · rfl
  · exact norm_not (precomp e h)

/-- Lost under `e1` implies lost under `e1 ∘ e2`. -/
theorem lost_comp {n k m : ℕ} (e1 : (Fin k → Bool) → (Fin m → Bool)) (e2 : (Fin n → Bool) → (Fin k → Bool))
    (h2 : ∀ q, Atom (fun y => e2 y q)) {g : ℕ → BF m} {i : ℕ} (h : lostGate e1 g i) :
    lostGate (fun y => e1 (e2 y)) g i := by
  rcases h with t | ⟨l, hl, nt, e⟩
  · exact Or.inl (triv_cmp e2 h2 t)
  · have e' : norm (precomp (fun y => e1 (e2 y)) (g l)) = norm (precomp (fun y => e1 (e2 y)) (g i)) :=
      norm_precomp e2 e
    by_cases ht : Triv (precomp (fun y => e1 (e2 y)) (g l))
    · exact Or.inl ((triv_congr e').mp ht)
    · exact Or.inr ⟨l, hl, ht, e'⟩

/-- Gates lost under the single tie at level 0 / level 1 / the block, and the joint part. -/
noncomputable def L0 (w k : ℕ) (c0 : Bool) (g : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter (lostGate (embIns (w + 2) c0 0) g)
noncomputable def L1 (w k : ℕ) (c1 : Bool) (g : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter (lostGate (embIns (w + 2) c1 1) g)
noncomputable def LB (w k : ℕ) (c0 c1 : Bool) (g : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter (lostGate (blk w c0 c1) g)
/-- Joint part: lost under the block tie but under neither single tie. -/
noncomputable def JB (w k : ℕ) (c0 c1 : Bool) (g : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  LB w k c0 c1 g \ (L0 w k c0 g ∪ L1 w k c1 g)

theorem lost0_sub (w k : ℕ) (c0 c1 : Bool) (g : ℕ → BF (2 * (w + 3))) : L0 w k c0 g ⊆ LB w k c0 c1 g := by
  intro i hi
  obtain ⟨hr, h⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hr, lost_comp _ _ (embIns_atom (w + 1) c1 0) h⟩

theorem lost1_sub (w k : ℕ) (c0 c1 : Bool) (g : ℕ → BF (2 * (w + 3))) : L1 w k c1 g ⊆ LB w k c0 c1 g := by
  intro i hi
  obtain ⟨hr, h⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hr, ?_⟩
  have e : blk w c0 c1 = fun y => embIns (w + 2) c1 1 (embIns (w + 1) c0 0 y) := funext (blk_comm w c0 c1)
  rw [e]
  exact lost_comp _ _ (embIns_atom (w + 1) c0 0) h

theorem block_loss_eq {w k : ℕ} {S : Finset (BF (2 * (w + 3)))} {g U V : ℕ → BF (2 * (w + 3))}
    {op : ℕ → Bool → Bool → Bool} (D : Der S k g op U V) (c0 c1 : Bool) :
    N (S.image (precomp (blk w c0 c1))) + (L0 w k c0 g ∪ L1 w k c1 g).card + (JB w k c0 c1 g).card = N S := by
  have h := der_exact_loss (blk w c0 c1) (blk_atom w c0 c1) D
  have hsub : L0 w k c0 g ∪ L1 w k c1 g ⊆ LB w k c0 c1 g :=
    Finset.union_subset (lost0_sub w k c0 c1 g) (lost1_sub w k c0 c1 g)
  have := Finset.card_sdiff_add_card_eq_card hsub
  unfold JB
  unfold LB at this hsub ⊢
  omega

/-- **Trade-off identity.** Block loss `= |L0| + |L1| − |L0 ∩ L1| + |J|`. -/
theorem block_loss_tradeoff {w k : ℕ} {S : Finset (BF (2 * (w + 3)))} {g U V : ℕ → BF (2 * (w + 3))}
    {op : ℕ → Bool → Bool → Bool} (D : Der S k g op U V) (c0 c1 : Bool) :
    N (S.image (precomp (blk w c0 c1))) + (L0 w k c0 g).card + (L1 w k c1 g).card + (JB w k c0 c1 g).card =
      N S + (L0 w k c0 g ∩ L1 w k c1 g).card := by
  have h := block_loss_eq D c0 c1
  have := Finset.card_union_add_card_inter (L0 w k c0 g) (L1 w k c1 g)
  omega

/-- **OPEN (OverlapPaid).** At some tie vector the overlap of the two single-tie lost sets is paid for:
`|L0| + |L1| + |J| ≥ 12 + |L0 ∩ L1|`, in some derivation. -/
def OverlapPaid : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∃ (c0 c1 : Bool) (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 3))), Der S k g op U V ∧
      12 + (L0 w k c0 g ∩ L1 w k c1 g).card ≤
        (L0 w k c0 g).card + (L1 w k c1 g).card + (JB w k c0 c1 g).card

theorem topBlock2_iff_overlapPaid : TopBlock2 ↔ OverlapPaid := by
  constructor
  · intro H w S hS hW
    obtain ⟨c0, c1, h⟩ := H w S hS hW
    obtain ⟨k, g, op, U, V, D⟩ := exists_der hS
    have := block_loss_tradeoff D c0 c1
    exact ⟨c0, c1, k, g, op, U, V, D, by omega⟩
  · intro H w S hS hW
    obtain ⟨c0, c1, k, g, op, U, V, D, h⟩ := H w S hS hW
    have := block_loss_tradeoff D c0 c1
    exact ⟨c0, c1, by omega⟩

/-- **Hypothesis (TopFive01, not proved here).** Each single tie at level 0 or 1 loses at least five. -/
def TopFive01 : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∀ c : Bool, N (S.image (precomp (embIns (w + 2) c 0))) + 5 ≤ N S ∧
      N (S.image (precomp (embIns (w + 2) c 1))) + 5 ≤ N S

/-- **OPEN (CoincidencePaid).** At some tie vector, every gate lost under both single ties beyond the
slack `(|L0| − 5) + (|L1| − 5)` is matched by a joint loss, with two to spare:
`|L0 ∩ L1| + 12 ≤ |L0| + |L1| + |J|` restated without the `5 + 5`. -/
def CoincidencePaid : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∃ (c0 c1 : Bool) (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 3))), Der S k g op U V ∧
      (L0 w k c0 g ∩ L1 w k c1 g).card + 2 ≤
        ((L0 w k c0 g).card - 5) + ((L1 w k c1 g).card - 5) + (JB w k c0 c1 g).card

theorem topBlock2_of_five_coincidence (h5 : TopFive01) (H : CoincidencePaid) : TopBlock2 := by
  intro w S hS hW
  obtain ⟨c0, c1, k, g, op, U, V, D, h⟩ := H w S hS hW
  have := block_loss_tradeoff D c0 c1
  have a := (h5 w S hS hW c0).1
  have b := (h5 w S hS hW c1).2
  have a' := der_exact_loss (embIns (w + 2) c0 0) (embIns_atom (w + 2) c0 0) D
  have b' := der_exact_loss (embIns (w + 2) c1 1) (embIns_atom (w + 2) c1 1) D
  unfold L0 L1 at *
  exact ⟨c0, c1, by omega⟩

/-! ## Mechanism lemmas: coincidences and who pays for them -/

theorem const_comp {n k m : ℕ} (e1 : (Fin k → Bool) → (Fin m → Bool)) (e2 : (Fin n → Bool) → (Fin k → Bool))
    {f : BF m} (h : ∃ b, precomp e1 f = fun _ => b) : ∃ b, precomp (fun y => e1 (e2 y)) f = fun _ => b := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, funext fun y => congrFun hb (e2 y)⟩

theorem const0_blk (w : ℕ) (c0 c1 : Bool) {f : BF (2 * (w + 3))}
    (h : ∃ b, precomp (embIns (w + 2) c0 0) f = fun _ => b) : ∃ b, precomp (blk w c0 c1) f = fun _ => b :=
  const_comp _ (embIns (w + 1) c1 0) h

theorem const1_blk (w : ℕ) (c0 c1 : Bool) {f : BF (2 * (w + 3))}
    (h : ∃ b, precomp (embIns (w + 2) c1 1) f = fun _ => b) : ∃ b, precomp (blk w c0 c1) f = fun _ => b := by
  have e : blk w c0 c1 = fun y => embIns (w + 2) c1 1 (embIns (w + 1) c0 0 y) := funext (blk_comm w c0 c1)
  rw [e]; exact const_comp _ _ h

/-- **Coincidence (cross gate).** A gate with one input constant under the level-0 tie and the other
constant under the level-1 tie (e.g. `a_1 ⊕ b_0`, or `a_1 ⊕ G` with `G` a level-0 comparison) is lost
under both single ties and dead under the block tie. -/
theorem cross_gate {w k : ℕ} {S : Finset (BF (2 * (w + 3)))} {g U V : ℕ → BF (2 * (w + 3))}
    {op : ℕ → Bool → Bool → Bool} (D : Der S k g op U V) (c0 c1 : Bool) {i : ℕ} (hi : i < k)
    (hU : ∃ b, precomp (embIns (w + 2) c0 0) (U i) = fun _ => b)
    (hV : ∃ b, precomp (embIns (w + 2) c1 1) (V i) = fun _ => b) :
    i ∈ L0 w k c0 g ∩ L1 w k c1 g ∧ DeadB w c0 c1 g i := by
  refine ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩⟩, ?_⟩
  · exact lost_of_const_input _ (embIns_atom (w + 2) c0 0) D hi (Or.inl hU)
  · exact lost_of_const_input _ (embIns_atom (w + 2) c1 1) D hi (Or.inr hV)
  · obtain ⟨a, ha⟩ := const0_blk w c0 c1 hU
    obtain ⟨b, hb⟩ := const1_blk w c0 c1 hV
    exact ⟨op i a b, funext fun y => by
      have e1 := congrFun ha y; have e2 := congrFun hb y
      simp only [precomp] at e1 e2 ⊢; rw [D.gate i hi]; simp only; rw [e1, e2]⟩

/-- **Payment.** A gate with an input that is constant under the block tie (a block literal or a dead
gate, in particular a cross gate) is lost under the block tie; if it survives both single ties it is a
joint loss. -/
theorem reader_of_dead_joint {w k : ℕ} {S : Finset (BF (2 * (w + 3)))} {g U V : ℕ → BF (2 * (w + 3))}
    {op : ℕ → Bool → Bool → Bool} (D : Der S k g op U V) (c0 c1 : Bool) {i : ℕ} (hi : i < k)
    (hc : (∃ b, precomp (blk w c0 c1) (U i) = fun _ => b) ∨ ∃ b, precomp (blk w c0 c1) (V i) = fun _ => b)
    (h0 : i ∉ L0 w k c0 g) (h1 : i ∉ L1 w k c1 g) : i ∈ JB w k c0 c1 g := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
    lost_of_const_input _ (blk_atom w c0 c1) D hi hc⟩, ?_⟩
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact h0 h
  · exact h1 h

/-- A gate that survives both single ties has no input constant under either single tie; so a joint
loss through a constant input comes from an input that is constant only on the block cube. -/
theorem survivor_inputs_live {w k : ℕ} {S : Finset (BF (2 * (w + 3)))} {g U V : ℕ → BF (2 * (w + 3))}
    {op : ℕ → Bool → Bool → Bool} (D : Der S k g op U V) (c0 c1 : Bool) {i : ℕ} (hi : i < k)
    (h0 : i ∉ L0 w k c0 g) (h1 : i ∉ L1 w k c1 g) :
    (¬ ∃ b, precomp (embIns (w + 2) c0 0) (U i) = fun _ => b) ∧
    (¬ ∃ b, precomp (embIns (w + 2) c0 0) (V i) = fun _ => b) ∧
    (¬ ∃ b, precomp (embIns (w + 2) c1 1) (U i) = fun _ => b) ∧
    (¬ ∃ b, precomp (embIns (w + 2) c1 1) (V i) = fun _ => b) := by
  have m := Finset.mem_range.mpr hi
  refine ⟨fun h => h0 (Finset.mem_filter.mpr ⟨m, lost_of_const_input _ (embIns_atom _ _ _) D hi (Or.inl h)⟩),
    fun h => h0 (Finset.mem_filter.mpr ⟨m, lost_of_const_input _ (embIns_atom _ _ _) D hi (Or.inr h)⟩),
    fun h => h1 (Finset.mem_filter.mpr ⟨m, lost_of_const_input _ (embIns_atom _ _ _) D hi (Or.inl h)⟩),
    fun h => h1 (Finset.mem_filter.mpr ⟨m, lost_of_const_input _ (embIns_atom _ _ _) D hi (Or.inr h)⟩)⟩

end SortVsCheck

#print axioms SortVsCheck.blk_comm
#print axioms SortVsCheck.lost_comp
#print axioms SortVsCheck.block_loss_tradeoff
#print axioms SortVsCheck.topBlock2_iff_overlapPaid
#print axioms SortVsCheck.topBlock2_of_five_coincidence
#print axioms SortVsCheck.cross_gate
#print axioms SortVsCheck.reader_of_dead_joint
#print axioms SortVsCheck.survivor_inputs_live
