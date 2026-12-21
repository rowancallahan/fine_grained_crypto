module

public import SortVsCheck.Isolated
public import SortVsCheck.BlockRoute

/-!
# The top block of two levels: dead gates, frontier, and a split of `BlockSix 2`

Width `w + 3`. The block tie fixes levels `0` and `1` to values `c0`, `c1`
(`a_0 = b_0 = c0`, `a_1 = b_1 = c1`), as the single atom substitution
`blk w c0 c1 y = embIns (w+2) c0 0 (embIns (w+1) c1 0 y)`. Its residual is a sorter family of
width `w + 1`.

PROVED:
* `blk_atom`, `blk_image` (residual = two successive single ties), `blk_fam` (residual is a sorter
  family of width `w + 1`).
* `out0_dead`, `out1_dead`, `swapB_dead`: the four block outputs and every swap class
  output_l ⊕ literal_l' (`l, l' ∈ {0, 1}`) restrict to constants.
* `blk_frontier_lost_untyped`: a gate that is not dead under the block tie but has a dead gate input
  is lost and is not block-typed (block output, block reader, block swap).
* `topBlock2_of_split`: `TopBlockSplit → TopBlock2`; `topBlock2_of_ten_two`:
  `TypedTen ∧ TwoFrontier` (at a common tie vector) `→ TopBlockSplit`;
  `blockSix2_of_topBlock2 : TopBlock2 → BlockSix 2`.

OPEN: `TopBlock2`, `TopBlockSplit`, `TypedPlusUntyped` (`BlockTradeoff.lean`).

**`TypedTenTwoFrontier` is REFUTED on data as a split** (ladder lead, STATUS_longkeys.md,
"Blocks after DeepSix"; machine lead's 25-gate circuit). Old: some tie vector has `≥ 10` typed
lost gates and `≥ 2` frontier gates. Observed (typed, untyped) = (9, 4) on 791 circuits, (8, 5) on
279, also (9, 5), (8, 6), and a top block of 14 = 7–8 typed + 6 constant successors; the minimum of
typed + untyped is 13. New: `TypedPlusUntyped` (BlockTradeoff.lean), the trade-off form in which
every missing typed class is paid by an extra frontier gate. Why: typed classes do coincide
(reader = reader across levels, output = reader), but each coincidence appears with extra
constant successors. The proved implications (`topBlockSplit_of_ten_two`, `topBlock2_of_split`,
`blockSix2_of_topBlock2`) are kept.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- Composition of atom substitutions is an atom substitution. -/
theorem atom_comp2 {n k m : ℕ} (e1 : (Fin k → Bool) → (Fin m → Bool)) (e2 : (Fin n → Bool) → (Fin k → Bool))
    (h1 : ∀ p, Atom (fun y => e1 y p)) (h2 : ∀ q, Atom (fun y => e2 y q)) :
    ∀ p, Atom (fun y => e1 (e2 y) p) := by
  intro p
  rcases h1 p with ⟨b, hb⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨b, funext fun y => congrFun hb (e2 y)⟩
  · have := h2 q
    rcases this with ⟨b, hb⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨b, funext fun y => by rw [congrFun hq (e2 y)]; exact congrFun hb y⟩
    · exact Or.inr ⟨r, funext fun y => by rw [congrFun hq (e2 y)]; exact congrFun hr y⟩

/-- Block substitution of the top two levels. -/
def blk (w : ℕ) (c0 c1 : Bool) (y : Fin (2 * (w + 1)) → Bool) : Fin (2 * (w + 3)) → Bool :=
  embIns (w + 2) c0 0 (embIns (w + 1) c1 0 y)

theorem blk_atom (w : ℕ) (c0 c1 : Bool) : ∀ p, Atom (fun y => blk w c0 c1 y p) := fun p =>
  atom_comp2 (n := 2 * (w + 1)) (k := 2 * (w + 2)) (m := 2 * (w + 3))
    (embIns (w + 2) c0 0) (embIns (w + 1) c1 0) (embIns_atom (w + 2) c0 0) (embIns_atom (w + 1) c1 0) p

theorem precomp_blk (w : ℕ) (c0 c1 : Bool) (f : BF (2 * (w + 3))) :
    precomp (blk w c0 c1) f = precomp (embIns (w + 1) c1 0) (precomp (embIns (w + 2) c0 0) f) := rfl

theorem blk_image (w : ℕ) (c0 c1 : Bool) (S : Finset (BF (2 * (w + 3)))) :
    S.image (precomp (blk w c0 c1)) =
      (S.image (precomp (embIns (w + 2) c0 0))).image (precomp (embIns (w + 1) c1 0)) := by
  rw [Finset.image_image]; rfl

/-- Single tie with any value keeps the sorter wires. -/
theorem sort2_embIns_wires {m : ℕ} (c : Bool) (j : Fin (m + 1)) {S : Finset (BF (2 * (m + 1)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (m + 1) z p)) :
    ∀ p, IsWire (S.image (precomp (embIns m c j))) (fun z => sort2 m z p) := by
  intro p
  obtain ⟨i, k, rfl⟩ := pos_surjective p
  have e : (fun z => sort2 m z (pos i k)) =
      precomp (embIns m c j) (fun z => sort2 (m + 1) z (pos i (j.succAbove k))) := by
    funext z; exact (sort2_embIns m c j z i k).symm
  rw [e]
  exact isWire_cmp _ (embIns_atom m c j) (hW _)

theorem blk_fam {w : ℕ} (c0 c1 : Bool) {S : Finset (BF (2 * (w + 3)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 3) z p)) :
    TwoFam (w + 1) (S.image (precomp (blk w c0 c1))) := by
  rw [blk_image]
  refine ⟨sl_cmp _ (embIns_atom _ _ _) (sl_cmp _ (embIns_atom _ _ _) hS), ?_⟩
  exact sort2_embIns_wires c1 0 (sort2_embIns_wires c0 0 hW)

/-- Output at the inserted position is the inserted constant. -/
theorem sort2_embIns_same (m : ℕ) (c : Bool) (j : Fin (m + 1)) (z : Fin (2 * m) → Bool) (i : Fin 2) :
    sort2 (m + 1) (embIns m c j z) (pos i j) = c := by
  rcases le_or_gt (val (key (embIns m c j z) 0)) (val (key (embIns m c j z) 1)) with h | h
  · rw [sort2_of_le h, embIns_same]
  · rw [sort2_of_gt h, embIns_same]

/-- Block outputs and literals. -/
def outBk (w : ℕ) (r : Fin 2) (l : Fin (w + 3)) : BF (2 * (w + 3)) := fun z => sort2 (w + 3) z (pos r l)
def litBk (w : ℕ) (r : Fin 2) (l : Fin (w + 3)) : BF (2 * (w + 3)) := fun z => z (pos r l)

theorem blk_val0 (w : ℕ) (c0 c1 : Bool) (r : Fin 2) (y : Fin (2 * (w + 1)) → Bool) :
    blk w c0 c1 y (pos r 0) = c0 := by simp [blk]

theorem blk_val1 (w : ℕ) (c0 c1 : Bool) (r : Fin 2) (y : Fin (2 * (w + 1)) → Bool) :
    blk w c0 c1 y (pos r 1) = c1 := by
  have : (1 : Fin (w + 3)) = (0 : Fin (w + 3)).succAbove 0 := by
    ext; simp [Fin.succAbove]
  simp only [blk]; rw [this, embIns_succAbove, embIns_same]

theorem out0_dead (w : ℕ) (c0 c1 : Bool) (r : Fin 2) :
    precomp (blk w c0 c1) (outBk w r 0) = fun _ => c0 := by
  funext y; simp only [precomp, outBk, blk]; exact sort2_embIns_same _ _ _ _ _

theorem out1_dead (w : ℕ) (c0 c1 : Bool) (r : Fin 2) :
    precomp (blk w c0 c1) (outBk w r 1) = fun _ => c1 := by
  funext y
  have h1 : (1 : Fin (w + 3)) = (0 : Fin (w + 3)).succAbove 0 := by ext; simp [Fin.succAbove]
  simp only [precomp, outBk, blk]
  rw [h1, sort2_embIns, sort2_embIns_same]

theorem lit_blk_const (w : ℕ) (c0 c1 : Bool) (r : Fin 2) (l : Fin (w + 3)) (hl : l.val < 2) :
    ∃ b, precomp (blk w c0 c1) (litBk w r l) = fun _ => b := by
  rcases (show l = 0 ∨ l = 1 by
      rcases l with ⟨_ | _ | l, h⟩ <;> simp_all) with rfl | rfl
  · exact ⟨c0, funext fun y => blk_val0 w c0 c1 r y⟩
  · exact ⟨c1, funext fun y => blk_val1 w c0 c1 r y⟩

theorem out_blk_const (w : ℕ) (c0 c1 : Bool) (r : Fin 2) (l : Fin (w + 3)) (hl : l.val < 2) :
    ∃ b, precomp (blk w c0 c1) (outBk w r l) = fun _ => b := by
  rcases (show l = 0 ∨ l = 1 by
      rcases l with ⟨_ | _ | l, h⟩ <;> simp_all) with rfl | rfl
  · exact ⟨c0, out0_dead w c0 c1 r⟩
  · exact ⟨c1, out1_dead w c0 c1 r⟩

theorem swapB_dead (w : ℕ) (c0 c1 : Bool) (r s : Fin 2) (l l' : Fin (w + 3)) (hl : l.val < 2)
    (hl' : l'.val < 2) :
    ∃ b, precomp (blk w c0 c1) (fun z => xor (outBk w r l z) (litBk w s l' z)) = fun _ => b := by
  obtain ⟨a, ha⟩ := out_blk_const w c0 c1 r l hl
  obtain ⟨b, hb⟩ := lit_blk_const w c0 c1 s l' hl'
  exact ⟨xor a b, funext fun y => by
    have e1 := congrFun ha y; have e2 := congrFun hb y
    simp only [precomp] at e1 e2 ⊢; rw [e1, e2]⟩

/-- Block-typed gate: a block output, a block reader, or a block swap. -/
def BlkTyped (w : ℕ) (g U V : ℕ → BF (2 * (w + 3))) (i : ℕ) : Prop :=
  (∃ (r : Fin 2) (l : Fin (w + 3)), l.val < 2 ∧ norm (g i) = norm (outBk w r l)) ∨
  (∃ (r : Fin 2) (l : Fin (w + 3)) (b : Bool), l.val < 2 ∧
    (U i = (fun z => xor b (litBk w r l z)) ∨ V i = (fun z => xor b (litBk w r l z)))) ∨
  (∃ (r s : Fin 2) (l l' : Fin (w + 3)), l.val < 2 ∧ l'.val < 2 ∧
    norm (g i) = norm (fun z => xor (outBk w r l z) (litBk w s l' z)))

def DeadB (w : ℕ) (c0 c1 : Bool) (g : ℕ → BF (2 * (w + 3))) (i : ℕ) : Prop :=
  ∃ b, precomp (blk w c0 c1) (g i) = fun _ => b

/-- **Block frontier lemma.** -/
theorem blk_frontier_lost_untyped {w k : ℕ} {T : Finset (BF (2 * (w + 3)))}
    {g U V : ℕ → BF (2 * (w + 3))} {op : ℕ → Bool → Bool → Bool} (D : Der T k g op U V)
    (c0 c1 : Bool) {i l : ℕ} (hi : i < k) (hnd : ¬ DeadB w c0 c1 g i) (hli : l < i)
    (hin : U i = g l ∨ V i = g l) (hl : DeadB w c0 c1 g l) :
    lostGate (blk w c0 c1) g i ∧ ¬ BlkTyped w g U V i := by
  have hdead : ∀ {X Y : BF (2 * (w + 3))}, (∃ b, precomp (blk w c0 c1) X = fun _ => b) →
      (∃ b, precomp (blk w c0 c1) Y = fun _ => b) → (U i = X ∧ V i = Y ∨ U i = Y ∧ V i = X) →
      DeadB w c0 c1 g i := by
    rintro X Y ⟨a, ha⟩ ⟨b, hb⟩ h
    have hg := D.gate i hi
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨op i a b, by
        funext y; have e1 := congrFun ha y; have e2 := congrFun hb y
        simp only [precomp] at e1 e2 ⊢; rw [hg]; simp only; rw [h1, h2, e1, e2]⟩
    · exact ⟨op i b a, by
        funext y; have e1 := congrFun ha y; have e2 := congrFun hb y
        simp only [precomp] at e1 e2 ⊢; rw [hg]; simp only; rw [h1, h2, e1, e2]⟩
  refine ⟨lost_of_const_input _ (blk_atom w c0 c1) D hi ?_, ?_⟩
  · rcases hin with h | h
    · exact Or.inl (by rw [h]; exact hl)
    · exact Or.inr (by rw [h]; exact hl)
  · rintro (⟨r, l', hl', hr⟩ | ⟨r, l', b, hl', hr⟩ | ⟨r, s, l1, l2, h1, h2, hr⟩)
    · exact hnd (norm_dead _ hr (out_blk_const w c0 c1 r l' hl'))
    · obtain ⟨a, ha⟩ := lit_blk_const w c0 c1 r l' hl'
      have hlit : ∃ c, precomp (blk w c0 c1) (fun z => xor b (litBk w r l' z)) = fun _ => c :=
        ⟨xor b a, funext fun y => by have := congrFun ha y; simp only [precomp] at this ⊢; rw [this]⟩
      have glnt : ¬ Triv (g l) := D.nt l (hli.trans hi)
      have litT : Triv (fun z : Fin (2 * (w + 3)) → Bool => xor b (litBk w r l' z)) := by
        cases b
        · exact Or.inr ⟨pos r l', false, by funext z; simp [litBk]⟩
        · exact Or.inr ⟨pos r l', true, by funext z; simp [litBk]⟩
      rcases hr with h | h <;> rcases hin with h' | h'
      · exact absurd (h' ▸ h ▸ litT) glnt
      · exact hnd (hdead hlit hl (Or.inl ⟨h, h'⟩))
      · exact hnd (hdead hl hlit (Or.inl ⟨h', h⟩))
      · exact absurd (h' ▸ h ▸ litT) glnt
    · exact hnd (norm_dead _ hr (swapB_dead w c0 c1 r s l1 l2 h1 h2))

/-- **REFUTED (TopBlock2)** by `CircTest.not_topBlock2` (BlockTen.lean, witness `blockTen4`).
Was: OPEN. Tying the top two levels loses at least 12 for some tie vector. -/
def TopBlock2 : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∃ c0 c1 : Bool, N (S.image (precomp (blk w c0 c1))) + 12 ≤ N S

/-- Lost block-typed gates and frontier gates in a derivation, at a tie vector. -/
noncomputable def typedLost (w k : ℕ) (c0 c1 : Bool) (g U V : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter fun i => lostGate (blk w c0 c1) g i ∧ BlkTyped w g U V i

noncomputable def frontierB (w k : ℕ) (c0 c1 : Bool) (g U V : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter fun i => ¬ DeadB w c0 c1 g i ∧
    ∃ l < i, (U i = g l ∨ V i = g l) ∧ DeadB w c0 c1 g l

/-- **OPEN (TopBlockSplit).** Some tie vector has typed lost + frontier ≥ 12, in every derivation. -/
def TopBlockSplit : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∃ c0 c1 : Bool, ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 3))), Der S k g op U V →
      12 ≤ (typedLost w k c0 c1 g U V).card + (frontierB w k c0 c1 g U V).card

theorem topBlock2_of_split (H : TopBlockSplit) : TopBlock2 := by
  intro w S hS hW
  obtain ⟨c0, c1, h⟩ := H w S hS hW
  refine ⟨c0, c1, ?_⟩
  obtain ⟨k, g, op, U, V, D⟩ := exists_der hS
  have hcount := h k g op U V D
  have hex := der_exact_loss (blk w c0 c1) (blk_atom w c0 c1) D
  set L := (Finset.range k).filter (lostGate (blk w c0 c1) g)
  have hsub : typedLost w k c0 c1 g U V ∪ frontierB w k c0 c1 g U V ⊆ L := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hr, hl, -⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hr, hl⟩
    · obtain ⟨hr, hnd, l, hli, hin, hl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hr, (blk_frontier_lost_untyped D c0 c1
        (Finset.mem_range.mp hr) hnd hli hin hl).1⟩
  have hdisj : Disjoint (typedLost w k c0 c1 g U V) (frontierB w k c0 c1 g U V) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨hr, -, ht⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, hnd, l, hli, hin, hl⟩ := Finset.mem_filter.mp hx'
    exact (blk_frontier_lost_untyped D c0 c1 (Finset.mem_range.mp hr) hnd hli hin hl).2 ht
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

/-- **OPEN (TypedTen, TwoFrontier)** at a common tie vector. -/
def TypedTenTwoFrontier : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∃ c0 c1 : Bool, ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 3))), Der S k g op U V →
      10 ≤ (typedLost w k c0 c1 g U V).card ∧ 2 ≤ (frontierB w k c0 c1 g U V).card

theorem topBlockSplit_of_ten_two (H : TypedTenTwoFrontier) : TopBlockSplit := by
  intro w S hS hW
  obtain ⟨c0, c1, h⟩ := H w S hS hW
  exact ⟨c0, c1, fun k g op U V D => by have := h k g op U V D; omega⟩

/-- `TopBlock2 → BlockSix 2` (the top block supplies the residual). Premise refuted (`not_topBlock2`): moot. -/
theorem blockSix2_of_topBlock2 (H : TopBlock2) : BlockSix 2 := by
  intro m hm S hF _
  obtain ⟨w, rfl⟩ : ∃ w, m = w + 1 := ⟨m - 1, by omega⟩
  have hS : SL S := hF.1
  have hW : ∀ p, IsWire S (fun z => sort2 (w + 3) z p) := hF.2
  obtain ⟨c0, c1, h⟩ := H w S hS hW
  exact ⟨_, blk_fam c0 c1 hS hW, by omega⟩

end SortVsCheck

#print axioms SortVsCheck.blk_frontier_lost_untyped
#print axioms SortVsCheck.topBlock2_of_split
#print axioms SortVsCheck.blockSix2_of_topBlock2
