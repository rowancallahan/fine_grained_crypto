import SortVsCheck

/-!
# Mask death, part B: local extra losses of the block tie (extends MidFive.lean)

Width `w + 3`, derivation `D` of `S`. `L1` = gates lost under the level-1 tie at `c1`; `LB` = gates
lost under the block tie `blk w c0 c1`. MidFive.lean: `|LB \ L1|` = loss of the top tie of the
residual (`extra_card`).

`Loc` = gates that survive the level-1 tie and, under the block tie, are trivial or have an input
that is constant ("dead cone and its frontier").

PROVED:
* `exists_rep`       : every non-trivial restricted class has a first, surviving representative.
* `loc_subset`       : `Loc ⊆ LB \ L1`;  `resid_top_ge_loc` : top loss of the residual `≥ |Loc|`.
* `loc_of_triv`      : a gate non-trivial under the level-1 tie and trivial under the block tie
                       gives a member of `Loc` with the same level-1 class.
* `out0_loc`, `two_le_loc` : the two level-0 outputs give two distinct members of `Loc`.
* `xorReader_bconst`, `xorReader_norm` : a XOR-type level-1 reader has, under the level-1 tie, the
                       class of its mask, and is dead under the block tie as soon as its mask is.
* `dead_mask_loc`    : a surviving mask that is dead under the block tie is in `Loc`, and so is
                       every surviving gate that reads the mask or its reader.
* `lvl0_reader_loc`  : a surviving gate reading a level-0 literal is in `Loc`.
* `midSeq5_of_loc7 : HiddenLoc7 → MidSeq 5`.

OPEN: `HiddenLoc7` (data: holds on the corpus, see REPORT.md).
-/

namespace SortVsCheck
open scoped Classical
open Theta

/-- First surviving representative of a non-trivial restricted class. -/
theorem exists_rep {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (g : ℕ → BF m) (i : ℕ)
    (h : ¬Triv (precomp e (g i))) :
    ∃ l ≤ i, ¬lostGate e g l ∧ norm (precomp e (g l)) = norm (precomp e (g i)) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hl : lostGate e g i
    · rcases hl with t | ⟨l, hl, hnt, heq⟩
      · exact absurd t h
      · obtain ⟨l', hl', hn, he⟩ := ih l hl hnt
        exact ⟨l', hl'.trans hl.le, hn, he.trans heq⟩
    · exact ⟨i, le_rfl, hl, rfl⟩

variable {w : ℕ}

/-- Constant under the block tie. -/
def BConst (c0 c1 : Bool) (f : BF (2 * (w + 3))) : Prop :=
  ∃ b, precomp (blk w c0 c1) f = fun _ => b

/-- Survivors of the level-1 tie that are trivial, or have a constant input, under the block tie. -/
noncomputable def Loc (k : ℕ) (c0 c1 : Bool) (g U V : ℕ → BF (2 * (w + 3))) : Finset ℕ :=
  (Finset.range k).filter fun i => ¬lostGate (embIns (w + 2) c1 1) g i ∧
    (Triv (precomp (blk w c0 c1) (g i)) ∨ BConst c0 c1 (U i) ∨ BConst c0 c1 (V i))

variable {S : Finset (BF (2 * (w + 3)))} {k : ℕ} {g U V : ℕ → BF (2 * (w + 3))}
  {op : ℕ → Bool → Bool → Bool}

theorem mem_loc {c0 c1 : Bool} {i : ℕ} : i ∈ Loc k c0 c1 g U V ↔
    i < k ∧ ¬lostGate (embIns (w + 2) c1 1) g i ∧
      (Triv (precomp (blk w c0 c1) (g i)) ∨ BConst c0 c1 (U i) ∨ BConst c0 c1 (V i)) := by
  simp [Loc]

theorem loc_subset (D : Der S k g op U V) (c0 c1 : Bool) :
    Loc k c0 c1 g U V ⊆ LBset k c0 c1 g \ L1set k c1 g := by
  intro i hi
  obtain ⟨hk, hn, h⟩ := mem_loc.mp hi
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩, ?_⟩
  · rcases h with t | hU | hV
    · exact Or.inl t
    · exact lost_of_const_input _ (blk_atom w c0 c1) D hk (Or.inl hU)
    · exact lost_of_const_input _ (blk_atom w c0 c1) D hk (Or.inr hV)
  · intro h1; exact hn (Finset.mem_filter.mp h1).2

/-- The top tie of the level-1 residual loses at least `|Loc|` classes. -/
theorem resid_top_ge_loc (D : Der S k g op U V) (c0 c1 : Bool) :
    N (S.image (precomp (blk w c0 c1))) + (Loc k c0 c1 g U V).card ≤
      N (S.image (precomp (embIns (w + 2) c1 1))) := by
  have h1 := extra_card D c0 c1
  have h2 := Finset.card_le_card (loc_subset D c0 c1)
  omega

/-- A class that is non-trivial after the level-1 tie and trivial after the block tie is
represented in `Loc`. -/
theorem loc_of_triv (c0 c1 : Bool) {i : ℕ} (hi : i < k)
    (h1 : ¬Triv (precomp (embIns (w + 2) c1 1) (g i))) (hB : Triv (precomp (blk w c0 c1) (g i))) :
    ∃ l ≤ i, l ∈ Loc k c0 c1 g U V ∧
      norm (precomp (embIns (w + 2) c1 1) (g l)) = norm (precomp (embIns (w + 2) c1 1) (g i)) := by
  obtain ⟨l, hl, hn, he⟩ := exists_rep _ g i h1
  refine ⟨l, hl, mem_loc.mpr ⟨lt_of_le_of_lt hl hi, hn, Or.inl ?_⟩, he⟩
  have : norm (precomp (blk w c0 c1) (g l)) = norm (precomp (blk w c0 c1) (g i)) := by
    rw [precomp_blk', precomp_blk']; exact cmp_congr _ he
  exact (triv_congr this).mpr hB

theorem e1_out0 (c1 : Bool) (r : Fin 2) :
    precomp (embIns (w + 2) c1 1) (outBk w r 0) = fun y => sort2 (w + 2) y (pos r 0) := by
  funext y
  have h0 : (0 : Fin (w + 3)) = (1 : Fin (w + 3)).succAbove 0 := by ext; simp [Fin.succAbove]
  simp only [precomp, outBk]
  rw [h0, sort2_embIns]

theorem e1_out0_and (c1 : Bool) :
    precomp (embIns (w + 2) c1 1) (outBk w 0 0) = fun y => y (pos 0 0) && y (pos 1 0) := by
  rw [e1_out0]; funext y; exact sort2_top0 y

theorem e1_out0_or (c1 : Bool) :
    precomp (embIns (w + 2) c1 1) (outBk w 1 0) = fun y => y (pos 0 0) || y (pos 1 0) := by
  rw [e1_out0]; funext y; exact sort2_top1 y

theorem top_ne : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]

/-- Each level-0 output is represented in `Loc` (every tie vector, no hypothesis on the loss). -/
theorem out0_loc (D : Der S k g op U V) (hW : ∀ p, IsWire S (fun z => sort2 (w + 3) z p))
    (c0 c1 : Bool) (r : Fin 2) :
    ∃ l, l ∈ Loc k c0 c1 g U V ∧ norm (precomp (embIns (w + 2) c1 1) (g l)) =
      norm (precomp (embIns (w + 2) c1 1) (outBk w r 0)) := by
  have hnt1 : ¬Triv (precomp (embIns (w + 2) c1 1) (outBk w r 0)) := by
    fin_cases r
    · rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, e1_out0_and]; exact and_not_triv' top_ne
    · rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, e1_out0_or]; exact or_not_triv' top_ne
  have hnt : ¬Triv (outBk w r 0) := fun t => hnt1 (triv_cmp _ (embIns_atom _ _ _) t)
  have hmem : outBk w r 0 ∈ S := by
    rcases hW (pos r 0) with a | m
    · exact absurd (atom_triv a) hnt
    · exact m
  obtain ⟨i, hi, hgi⟩ := D.cover _ hmem hnt
  have e1 : norm (precomp (embIns (w + 2) c1 1) (g i)) =
      norm (precomp (embIns (w + 2) c1 1) (outBk w r 0)) := by rw [← hgi, norm_cmp_norm]
  have eB : norm (precomp (blk w c0 c1) (g i)) = norm (precomp (blk w c0 c1) (outBk w r 0)) := by
    rw [← hgi, norm_cmp_norm]
  obtain ⟨l, _, hl, he⟩ := loc_of_triv (U := U) (V := V) c0 c1 hi ((triv_congr e1).not.mpr hnt1)
    ((triv_congr eB).mpr (Or.inl ⟨c0, out0_dead w c0 c1 r⟩))
  exact ⟨l, hl, he.trans e1⟩

theorem two_le_loc (D : Der S k g op U V) (hW : ∀ p, IsWire S (fun z => sort2 (w + 3) z p))
    (c0 c1 : Bool) : 2 ≤ (Loc k c0 c1 g U V).card := by
  obtain ⟨l0, h0, e0⟩ := out0_loc D hW c0 c1 0
  obtain ⟨l1, h1, e1⟩ := out0_loc D hW c0 c1 1
  have hne : l0 ≠ l1 := by
    rintro rfl
    rw [e0, e1_out0_and, e1_out0_or] at e1
    exact and_or_norm_ne top_ne e1
  have : ({l0, l1} : Finset ℕ) ⊆ Loc k c0 c1 g U V := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h0
    · rw [Finset.mem_singleton.mp hx]; exact h1
  have hc := Finset.card_le_card this
  rwa [Finset.card_pair hne] at hc

/-- XOR-type reader of a level-1 literal with mask `M`. -/
def XorReader (f M : BF (2 * (w + 3))) : Prop :=
  ∃ (q : Fin 2) (e : Bool), f = fun z => xor e (xor (z (pos q 1)) (M z))

/-- Under the level-1 tie a XOR reader has the class of its mask. -/
theorem xorReader_norm {f M : BF (2 * (w + 3))} (h : XorReader f M) (c1 : Bool) :
    norm (precomp (embIns (w + 2) c1 1) f) = norm (precomp (embIns (w + 2) c1 1) M) := by
  obtain ⟨q, e, rfl⟩ := h
  have : (precomp (embIns (w + 2) c1 1) fun z => xor e (xor (z (pos q 1)) (M z))) =
      fun y => xor (xor e c1) (precomp (embIns (w + 2) c1 1) M y) := by
    funext y; simp only [precomp]; rw [embIns_same]
    cases e <;> cases c1 <;> cases M (embIns (w + 2) _ 1 y) <;> rfl
  rw [this]
  cases h' : xor e c1
  · simp
  · simpa using norm_not (precomp (embIns (w + 2) c1 1) M)

/-- **Mask death ⇒ reader death.** If the mask is constant under the block tie, so is the reader. -/
theorem xorReader_bconst {f M : BF (2 * (w + 3))} (h : XorReader f M) {c0 c1 : Bool}
    (hM : BConst c0 c1 M) : BConst c0 c1 f := by
  obtain ⟨q, e, rfl⟩ := h
  obtain ⟨b, hb⟩ := hM
  refine ⟨xor e (xor c1 b), funext fun y => ?_⟩
  have := congrFun hb y
  simp only [precomp] at this ⊢
  rw [blk_val1, this]

/-- A surviving mask that is dead under the block tie is in `Loc`, with every surviving gate that
reads the mask or its XOR reader. -/
theorem dead_mask_loc {c0 c1 : Bool} {t l : ℕ} (hl : l < k)
    (hx : XorReader (g t) (g l)) (hn : ¬lostGate (embIns (w + 2) c1 1) g l)
    (hM : BConst c0 c1 (g l)) :
    l ∈ Loc k c0 c1 g U V ∧ ∀ i < k, ¬lostGate (embIns (w + 2) c1 1) g i →
      (U i = g l ∨ V i = g l ∨ U i = g t ∨ V i = g t) → i ∈ Loc k c0 c1 g U V := by
  have ht := xorReader_bconst hx hM
  refine ⟨mem_loc.mpr ⟨hl, hn, Or.inl (Or.inl hM)⟩, fun i hi hni h => mem_loc.mpr ⟨hi, hni, ?_⟩⟩
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl (h ▸ hM))
  · exact Or.inr (Or.inr (h ▸ hM))
  · exact Or.inr (Or.inl (h ▸ ht))
  · exact Or.inr (Or.inr (h ▸ ht))

/-- A surviving gate reading a level-0 literal is in `Loc`. -/
theorem lvl0_reader_loc {c0 c1 : Bool} {i : ℕ} (hi : i < k)
    (hn : ¬lostGate (embIns (w + 2) c1 1) g i) (q : Fin 2) (b : Bool)
    (h : U i = (fun z => xor b (z (pos q 0))) ∨ V i = (fun z => xor b (z (pos q 0)))) :
    i ∈ Loc k c0 c1 g U V := by
  have hc : BConst c0 c1 (fun z : Fin (2 * (w + 3)) → Bool => xor b (z (pos q 0))) :=
    ⟨xor b c0, funext fun y => by simp only [precomp]; rw [blk_val0]⟩
  refine mem_loc.mpr ⟨hi, hn, ?_⟩
  rcases h with h | h
  · exact Or.inr (Or.inl (h ▸ hc))
  · exact Or.inr (Or.inr (h ▸ hc))

/-- **OPEN (HiddenLoc7).** If the level-1 tie at `c1` loses exactly 5, then for some `c0` and some
derivation at least seven survivors are trivial or have a constant input under the block tie. -/
def HiddenLoc7 : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∀ c1 : Bool, N (S.image (precomp (embIns (w + 2) c1 1))) + 5 = N S →
      ∃ (c0 : Bool) (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool)
        (U V : ℕ → BF (2 * (w + 3))), Der S k g op U V ∧ 7 ≤ (Loc k c0 c1 g U V).card

theorem midSeq5_of_loc7 (H : HiddenLoc7) : MidSeq 5 := by
  intro w S hS hW c1 h5
  obtain ⟨c0, k, g, op, U, V, D, h7⟩ := H w S hS hW c1 h5
  have := resid_top_ge_loc D c0 c1
  exact ⟨c0, by omega⟩

/-- **OPEN, claim (a) (HiddenReadersXor).** If level 1 is hidden at `c`, every reader of a level-1
literal is XOR-type. Data: 248/248 readers in 62 hidden (circuit, value) pairs. The half for readers
that are level-1 outputs is PROVED without the hypothesis (`out_reader_partner`, MaskA.lean). -/
def HiddenReadersXor : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SortFam (w + 1) S →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 3))),
      Der S k g op U V → ∀ c : Bool,
        N (S.image (precomp (embIns (w + 2) c 1))) + 5 = N S →
        ∀ t < k, ReaderJ (w := w + 1) 1 U V t →
          ∃ e : Bool, g t = fun z => xor e (xor (U t z) (V t z))

end SortVsCheck

#print axioms SortVsCheck.resid_top_ge_loc
#print axioms SortVsCheck.two_le_loc
#print axioms SortVsCheck.xorReader_norm
#print axioms SortVsCheck.dead_mask_loc
#print axioms SortVsCheck.lvl0_reader_loc
#print axioms SortVsCheck.midSeq5_of_loc7
