module

public import SortVsCheck.TopBlock3
public import SortVsCheck.DeepSix

/-!
# A block split for any substitution, and TopBlock3 through it

**Status update.** REFUTED on main or in BlockRefuteMarks.lean: `TopBlock3SplitD`, `TopBlock2SplitD`
(`not_topBlock3SplitD`, `not_topBlock2SplitD`), `Typed15Front3`, `Typed10Front2`, and the targets
`TopBlock2`, `TopBlock3` themselves; `TwoKeyTopSix` refuted at table level (`astraFourFive_tables`).
Still valid and reusable: `frontierE_lost`, `loss_of_split`, `N_tie_true` (general lemmas).

For an atom substitution `e` (a block tie of any size) and a derivation `D` of a family:

* `EDead e f`: `f` restricts to a constant.
* `deadTyped e k g U V`: gates `i < k` that are lost and either dead or read a dead trivial input
  (a dead literal/constant). It contains every block output, swap and block reader
  (`BlkTyped` in `TopBlock.lean`), and every internal dead gate.
* `frontierE e k g U V`: live gates with a dead gate input.
* `frontierE_lost` (PROVED, general frontier lemma): a frontier gate is lost and not in
  `deadTyped`. Same lemma for blocks of 2, 3, … .
* `loss_of_split` (PROVED): `N (S.image (precomp e)) + |deadTyped| + |frontierE| ≤ N S`.

Block 3 (`blk3`, `TopBlock3.lean`), block 2 (`blk`, `TopBlock.lean`):
* `TopBlock3SplitD`, `TopBlock2SplitD` (OPEN): some tie vector with `|deadTyped| + |frontierE| ≥ 18`
  (resp. `12`) in every derivation. PROVED `topBlock3_of_splitD`, `topBlock2_of_splitD`.
* `Typed15Front3`, `Typed10Front2` (OPEN, and FALSE on held circuits: see STATUS): fixed splits;
  PROVED they imply the `SplitD` forms.

Reduction to one level (PROVED, but its hypothesis `TwoKeyTopSix` is REFUTED by Astra's
`astraFourFive_tables`): `topBlock3_of_topSix : TwoKeyTopSix → TopBlock2 → TopBlock3`.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

variable {n m : ℕ}

def EDead (e : (Fin n → Bool) → (Fin m → Bool)) (f : BF m) : Prop := ∃ b, precomp e f = fun _ => b

/-- Lost gates that are dead or read a dead trivial input. -/
noncomputable def deadTyped (e : (Fin n → Bool) → (Fin m → Bool)) (k : ℕ) (g U V : ℕ → BF m) :
    Finset ℕ :=
  (Finset.range k).filter fun i => lostGate e g i ∧
    (EDead e (g i) ∨ ∃ f, Triv f ∧ EDead e f ∧ (U i = f ∨ V i = f))

/-- Live gates with a dead gate input. -/
noncomputable def frontierE (e : (Fin n → Bool) → (Fin m → Bool)) (k : ℕ) (g U V : ℕ → BF m) :
    Finset ℕ :=
  (Finset.range k).filter fun i => ¬ EDead e (g i) ∧ ∃ l < i, (U i = g l ∨ V i = g l) ∧ EDead e (g l)

/-- **General frontier lemma.** -/
theorem frontierE_lost (e : (Fin n → Bool) → (Fin m → Bool)) (he : ∀ p, Atom (fun y => e y p))
    {S : Finset (BF m)} {k : ℕ} {g U V : ℕ → BF m} {op : ℕ → Bool → Bool → Bool}
    (D : Der S k g op U V) {i : ℕ} (hi : i ∈ frontierE e k g U V) :
    lostGate e g i ∧ i ∉ deadTyped e k g U V := by
  obtain ⟨hr, hnd, l, hli, hin, hl⟩ := Finset.mem_filter.mp hi
  have hik := Finset.mem_range.mp hr
  have lost : lostGate e g i := lost_of_const_input e he D hik
    (hin.elim (fun h => Or.inl (by rw [h]; exact hl)) (fun h => Or.inr (by rw [h]; exact hl)))
  refine ⟨lost, fun ht => ?_⟩
  obtain ⟨-, -, hdt⟩ := Finset.mem_filter.mp ht
  rcases hdt with hd | ⟨f, hfT, hfd, hf⟩
  · exact hnd hd
  · apply hnd
    have glnt : ¬ Triv (g l) := D.nt l (hli.trans hik)
    have hg := D.gate i hik
    obtain ⟨a, ha⟩ := hfd
    obtain ⟨b, hb⟩ := hl
    rcases hf with h | h <;> rcases hin with h' | h'
    · exact absurd (h' ▸ h ▸ hfT) glnt
    · exact ⟨op i a b, funext fun y => by
        have e1 := congrFun ha y; have e2 := congrFun hb y
        simp only [precomp] at e1 e2 ⊢; rw [hg]; simp only; rw [h, h', e1, e2]⟩
    · exact ⟨op i b a, funext fun y => by
        have e1 := congrFun ha y; have e2 := congrFun hb y
        simp only [precomp] at e1 e2 ⊢; rw [hg]; simp only; rw [h, h', e1, e2]⟩
    · exact absurd (h' ▸ h ▸ hfT) glnt

/-- **Split assembly for any substitution.** -/
theorem loss_of_split (e : (Fin n → Bool) → (Fin m → Bool)) (he : ∀ p, Atom (fun y => e y p))
    {S : Finset (BF m)} {k : ℕ} {g U V : ℕ → BF m} {op : ℕ → Bool → Bool → Bool}
    (D : Der S k g op U V) :
    N (S.image (precomp e)) + ((deadTyped e k g U V).card + (frontierE e k g U V).card) ≤ N S := by
  have hex := der_exact_loss e he D
  have hsub : deadTyped e k g U V ∪ frontierE e k g U V ⊆ (Finset.range k).filter (lostGate e g) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hr, hl, -⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hr, hl⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (frontierE_lost e he D hx).1⟩
  have hdisj : Disjoint (deadTyped e k g U V) (frontierE e k g U V) :=
    Finset.disjoint_left.mpr fun x hx hx' => (frontierE_lost e he D hx').2 hx
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

theorem blk3_atom (w : ℕ) (c0 c1 c2 : Bool) : ∀ p, Atom (fun y => blk3 w c0 c1 c2 y p) := fun p =>
  atom_comp2 (n := 2 * (w + 1)) (k := 2 * (w + 3)) (m := 2 * (w + 4))
    (embIns (w + 3) c0 0) (blk w c1 c2) (embIns_atom (w + 3) c0 0) (blk_atom w c1 c2) p

/-- **OPEN (TopBlock3SplitD).** -/
def TopBlock3SplitD : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 4))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 4) z p)) →
    ∃ c0 c1 c2 : Bool, ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 4))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 4))), Der S k g op U V →
      18 ≤ (deadTyped (blk3 w c0 c1 c2) k g U V).card + (frontierE (blk3 w c0 c1 c2) k g U V).card

/-- **OPEN (TopBlock2SplitD).** -/
def TopBlock2SplitD : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∃ c0 c1 : Bool, ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 3))), Der S k g op U V →
      12 ≤ (deadTyped (blk w c0 c1) k g U V).card + (frontierE (blk w c0 c1) k g U V).card

theorem topBlock3_of_splitD (H : TopBlock3SplitD) : TopBlock3 := by
  intro w S hS hW
  obtain ⟨c0, c1, c2, h⟩ := H w S hS hW
  obtain ⟨k, g, op, U, V, D⟩ := exists_der hS
  have := loss_of_split _ (blk3_atom w c0 c1 c2) D
  exact ⟨c0, c1, c2, by have := h k g op U V D; omega⟩

theorem topBlock2_of_splitD (H : TopBlock2SplitD) : TopBlock2 := by
  intro w S hS hW
  obtain ⟨c0, c1, h⟩ := H w S hS hW
  obtain ⟨k, g, op, U, V, D⟩ := exists_der hS
  have := loss_of_split _ (blk_atom w c0 c1) D
  exact ⟨c0, c1, by have := h k g op U V D; omega⟩

/-- **OPEN, false on held circuits** (fixed split 15 + 3). -/
def Typed15Front3 : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 4))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 4) z p)) →
    ∃ c0 c1 c2 : Bool, ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 4))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 4))), Der S k g op U V →
      15 ≤ (deadTyped (blk3 w c0 c1 c2) k g U V).card ∧ 3 ≤ (frontierE (blk3 w c0 c1 c2) k g U V).card

theorem splitD3_of_typed15Front3 (H : Typed15Front3) : TopBlock3SplitD := fun w S hS hW => by
  obtain ⟨c0, c1, c2, h⟩ := H w S hS hW
  exact ⟨c0, c1, c2, fun k g op U V D => by have := h k g op U V D; omega⟩

/-- **OPEN, false on held circuits** (fixed split 10 + 2, with dead gates counted). -/
def Typed10Front2 : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∃ c0 c1 : Bool, ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 3))), Der S k g op U V →
      10 ≤ (deadTyped (blk w c0 c1) k g U V).card ∧ 2 ≤ (frontierE (blk w c0 c1) k g U V).card

theorem splitD2_of_typed10Front2 (H : Typed10Front2) : TopBlock2SplitD := fun w S hS hW => by
  obtain ⟨c0, c1, h⟩ := H w S hS hW
  exact ⟨c0, c1, fun k g op U V D => by have := h k g op U V D; omega⟩

/-! ### Reduction of block 3 to block 2 plus one level -/

theorem embIns_true_negIn (m : ℕ) (j : Fin (m + 1)) (z : Fin (2 * m) → Bool) :
    embIns m true j (negIn z) = negIn (embIns m false j z) := by
  funext p
  obtain ⟨i, k, rfl⟩ := pos_surjective p
  cases k using Fin.succAboveCases j with
  | x => simp [negIn]
  | p k => simp [negIn]

/-- The tie at value `1` is the dual of the value-`0` tie of the dual family. -/
theorem N_tie_true (m : ℕ) (j : Fin (m + 1)) (S : Finset (BF (2 * (m + 1)))) :
    N (S.image (precomp (embIns m true j))) = N ((S.image dual).image (precomp (embIns m false j))) := by
  have : S.image (precomp (embIns m true j)) =
      ((S.image dual).image (precomp (embIns m false j))).image dual := by
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext f z
    simp only [Function.comp, precomp, dual]
    rw [← embIns_true_negIn, negIn_negIn]
    simp
  rw [this, N_dual]

/-- `TwoKeyTopSix` (top level loses six at widths ≥ 4) plus `TopBlock2` give `TopBlock3`.
**Rests on a REFUTED hypothesis:** `TwoKeyTopSix` is false at table level (Astra,
`astraFourFive_tables`: a width-4 sorter losing exactly five at all eight single ties). Kept as a
correct implication; use `topBlock3_of_topSeq3` (TopBlock3Seq.lean) instead. -/
theorem topBlock3_of_topSix (H6 : TwoKeyTopSix) (H2 : TopBlock2) : TopBlock3 := by
  intro w S hS hW
  have h6 : ∃ c0, N (S.image (precomp (embIns (w + 3) c0 0))) + 6 ≤ N S := by
    rcases H6 (w + 2) (by omega) S hS hW with h | h
    · refine ⟨false, ?_⟩
      rw [← embAt_zero] at h; exact h
    · refine ⟨true, ?_⟩
      rw [N_tie_true]; rw [← embAt_zero] at h; exact h
  obtain ⟨c0, h0⟩ := h6
  have hR := sort2_embIns_wires c0 (0 : Fin (w + 4)) hW
  obtain ⟨c1, c2, h12⟩ := H2 w _ (sl_cmp _ (embIns_atom _ _ _) hS) hR
  refine ⟨c0, c1, c2, ?_⟩
  have e : (S.image (precomp (embIns (w + 3) c0 0))).image (precomp (blk w c1 c2)) =
      S.image (precomp (blk3 w c0 c1 c2)) := by
    rw [Finset.image_image]; rfl
  rw [e] at h12
  omega

/-- One step with `TwoKeyTopSix` (widths `≥ 4`). **Hypothesis REFUTED** (`astraFourFive_tables`). -/
theorem topSix_step (H : TwoKeyTopSix) {w : ℕ} (hw : 2 ≤ w)
    (hb : SortFamBound 2 (w + 1) (6 * (w + 1) - 4)) : SortFamBound 2 (w + 2) (6 * (w + 2) - 4) := by
  refine twoKeyN_iff.mpr fun S hS hW => ?_
  by_contra hc
  rcases H w hw S hS hW with h | h
  · rw [← embAt_zero] at h
    have := twoKeyN_iff.mp hb _ (tie0_fam 0 hS hW).1 (tie0_fam 0 hS hW).2
    omega
  · rw [← embAt_zero] at h
    have := twoKeyN_iff.mp hb _ (tie1_fam 0 hS hW).1 (tie1_fam 0 hS hW).2
    omega

/-- `TwoKeyTopSix` and `BlockSix2At2` (width 4) give `6m − 4` for every `m ≥ 4`, hence three keys.
**Rests on a REFUTED hypothesis** (`TwoKeyTopSix`, `astraFourFive_tables`); vacuous route. -/
theorem sixMinusFour_of_topSix_block22 (H : TwoKeyTopSix) (hB : BlockSix2At2) :
    ∀ m, 4 ≤ m → SortFamBound 2 m (6 * m - 4) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simpa using base4_of_blockSix2At2 hB
  | succ m hm ih =>
    obtain ⟨w, rfl⟩ : ∃ w, m = w + 1 := ⟨m - 1, by omega⟩
    exact topSix_step H (w := w) (by omega) ih

theorem strictSeparation_three_of_topSix_block22 (H : TwoKeyTopSix) (hB : BlockSix2At2) {W : ℕ}
    (hW : 1 ≤ W) : StrictSeparation 3 W := by
  rcases Nat.lt_or_ge W 5 with h | h
  · exact strictSeparation_three_le_four hW (by omega)
  · exact strictSeparation_three_of_sixMinusFour (sixMinusFour_of_topSix_block22 H hB) (by omega)

end SortVsCheck

#print axioms SortVsCheck.frontierE_lost
#print axioms SortVsCheck.loss_of_split
#print axioms SortVsCheck.topBlock3_of_splitD
#print axioms SortVsCheck.topBlock2_of_splitD
#print axioms SortVsCheck.topBlock3_of_topSix
#print axioms SortVsCheck.strictSeparation_three_of_topSix_block22
