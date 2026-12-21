module

public import SortVsCheck.TwoKeyWidth
public import SortVsCheck.CheckerExact

/-!
# Two keys: a fifth class per bit pair, the proved part of the case tree

`step4` peels the top bit pair `(x, y)` and loses four classes. Here is the proved part of the
case tree for a fifth class (`data/twokey/theory/notes.md`), for the substitution `t := false`:

* `lemma_K` (generalised `stepA`): let `g` be the first non-symmetric gate, reading `t ∈ {x, y}`.
  Fixing `t := false` kills every class in `KSet S x y g`, the set made of `g` and of all
  non-trivial classes of `S` that are functions of `(x, y)` alone (AND, OR and possibly
  `x ⊕ y`, `x ∧ ¬y`, `¬x ∧ y`).
* `step5_of_K4`: if `|KSet| ≥ 4` the top layer loses five classes (the fifth is `Mask.drop_one`
  for the other top variable `t'`).
* `step5_of_unmasked`: if after `t := false` the family is not `Mask.Masked` at `t'`, then
  `masking_dichotomy` kills two classes in the second step, five in total.
* The remaining case ("thin top": `|KSet| = 3` and masked at `t'`) is the explicit open
  proposition `TwoKeyThinMaskedOpen`. Everything stated with `_of_open` is CONDITIONAL on it.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-! ### Lemma K -/

theorem triv_one {m : ℕ} (u : Bool → Bool) (i : Fin m) :
    Triv (fun z : Fin m → Bool => u (z i)) := by
  cases h0 : u false <;> cases h1 : u true
  · exact Or.inl ⟨false, funext fun z => by cases hz : z i <;> simp [h0, h1]⟩
  · exact Or.inr ⟨i, false, funext fun z => by cases hz : z i <;> simp [h0, h1]⟩
  · exact Or.inr ⟨i, true, funext fun z => by cases hz : z i <;> simp [h0, h1]⟩
  · exact Or.inl ⟨true, funext fun z => by cases hz : z i <;> simp [h0, h1]⟩

/-- A function of `(x, y)` alone becomes trivial when `x` or `y` is fixed. -/
theorem triv_upd_two {m : ℕ} {x y t : Fin m} (hxy : x ≠ y) (ht : t = x ∨ t = y)
    (φ : Bool → Bool → Bool) :
    Triv (precomp (upd t false) (fun z : Fin m → Bool => φ (z x) (z y))) := by
  rcases ht with rfl | rfl
  · have e : precomp (upd t false) (fun z : Fin m → Bool => φ (z t) (z y)) =
        fun z => (fun b => φ false b) (z y) := by
      funext z; simp [precomp, upd_ne hxy.symm]
    rw [e]; exact triv_one (fun b => φ false b) y
  · have e : precomp (upd t false) (fun z : Fin m → Bool => φ (z x) (z t)) =
        fun z => (fun b => φ b false) (z x) := by
      funext z; simp [precomp, upd_ne hxy]
    rw [e]; exact triv_one (fun b => φ b false) x

/-- The non-trivial classes of `S` that are functions of `(x, y)` alone. -/
noncomputable def TwoVarClasses {m : ℕ} (S : Finset (BF m)) (x y : Fin m) : Finset (BF m) :=
  (S.filter fun f => ¬Triv f ∧ ∃ φ : Bool → Bool → Bool, f = fun z => φ (z x) (z y)).image norm

/-- The kill set `K`: the first non-symmetric gate `g` together with all classes of `S` that are
functions of `(x, y)` alone. -/
noncomputable def KSet {m : ℕ} (S : Finset (BF m)) (x y : Fin m) (g : BF m) : Finset (BF m) :=
  insert (norm g) (TwoVarClasses S x y)

/-- **Lemma K** (generalised `stepA`). Fixing `t := false`, for `t ∈ {x, y}` the variable read by
the first non-symmetric gate `g`, kills every class in `KSet S x y g`. -/
theorem lemma_K {m : ℕ} {S : Finset (BF m)} {x y t : Fin m} (hxy : x ≠ y) (ht : t = x ∨ t = y)
    {g : BF m} (hg : g ∈ S) (hgT : ¬Triv g) (hgP : ¬Sym2 x y g)
    (hgc : Triv (precomp (upd t false) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 x y h ∧
      norm (precomp (upd t false) h) = norm (precomp (upd t false) g)) :
    N (S.image (precomp (upd t false))) + (KSet S x y g).card ≤ N S := by
  have dead2 : ∀ f ∈ S, norm f ∈ TwoVarClasses S x y → Triv (precomp (upd t false) f) := by
    intro f _ hf
    simp only [TwoVarClasses, Finset.mem_image, Finset.mem_filter] at hf
    obtain ⟨f', ⟨_, _, φ, rfl⟩, e⟩ := hf
    exact (triv_congr (cmp_congr (upd t false) e)).1 (triv_upd_two hxy ht φ)
  refine drop_set (upd t false) (upd_atom t false) (S := S) (KSet S x y g) ?_ ?_
  · intro k hk
    simp only [KSet, Finset.mem_insert, TwoVarClasses, Finset.mem_image,
      Finset.mem_filter] at hk
    rcases hk with rfl | ⟨f, ⟨hf, hfT, _⟩, rfl⟩
    · exact ⟨g, hg, hgT, rfl⟩
    · exact ⟨f, hf, hfT, rfl⟩
  · intro f hf hfK
    simp only [KSet, Finset.mem_insert] at hfK
    rcases hfK with e | e
    · rcases hgc with hT | ⟨h, hh, hhT, hhP, heq⟩
      · exact Or.inl ((triv_congr (cmp_congr _ e)).2 hT)
      · by_cases e1 : norm h ∈ TwoVarClasses S x y
        · exact Or.inl ((triv_congr (cmp_congr _ e)).2 ((triv_congr heq).1 (dead2 h hh e1)))
        · refine Or.inr ⟨h, hh, hhT, ?_, heq.trans (cmp_congr _ e).symm⟩
          simp only [KSet, Finset.mem_insert, not_or]
          exact ⟨fun e3 => hgP (closed_norm sym2_op e3 hhP), e1⟩
    · exact Or.inl (dead2 f hf e)

/-- `AND`, `OR` and `g` are three distinct classes of `KSet`. -/
theorem three_le_card_KSet {m : ℕ} {S : Finset (BF m)} {x y : Fin m} (hxy : x ≠ y)
    (hm : (fun z : Fin m → Bool => z x && z y) ∈ S)
    (hM : (fun z : Fin m → Bool => z x || z y) ∈ S) {g : BF m} (hgP : ¬Sym2 x y g) :
    3 ≤ (KSet S x y g).card := by
  set a : BF m := fun z => z x && z y with ha
  set o : BF m := fun z => z x || z y with ho
  have sa : Sym2 x y a := fun z => by simp [ha, Bool.and_comm]
  have so : Sym2 x y o := fun z => by simp [ho, Bool.or_comm]
  have hag : norm a ≠ norm g := fun e => hgP (closed_norm sym2_op e sa)
  have hog : norm o ≠ norm g := fun e => hgP (closed_norm sym2_op e so)
  have hao : norm a ≠ norm o := and_or_norm_ne hxy
  have sub : ({norm a, norm o, norm g} : Finset (BF m)) ⊆ KSet S x y g := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [KSet, TwoVarClasses, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
    rcases hk with rfl | rfl | rfl
    · exact Or.inr ⟨a, ⟨hm, and_not_triv' hxy, fun b c => b && c, rfl⟩, rfl⟩
    · exact Or.inr ⟨o, ⟨hM, or_not_triv' hxy, fun b c => b || c, rfl⟩, rfl⟩
    · exact Or.inl rfl
  have hc : ({norm a, norm o, norm g} : Finset (BF m)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hao, hag]), Finset.card_pair hog]
  exact hc ▸ Finset.card_le_card sub

/-! ### The top layer of the two-key sorter -/

/-- The second output bit of the minimum. -/
def lowOut (w : ℕ) : BF (2 * (w + 2)) := fun z => sort2 (w + 2) z (pos 0 1)

theorem lowOut_notSym (w : ℕ) : ¬Sym2 (pos 0 0 : Fin (2 * (w + 2))) (pos 1 0) (lowOut w) := by
  intro h
  have h1 := h (fun p => decide (p = pos 1 0) || decide (p = pos 0 1))
  have e1 := low_gt (w := w)
    (z := fun p => (fun p => decide (p = pos 1 0) || decide (p = pos 0 1))
      (Equiv.swap (pos 0 0) (pos 1 0) p)) (by simp [pos_eq_iff]) (by simp [pos_eq_iff])
  have e2 := low_lt (w := w) (z := fun p => decide (p = pos 1 0) || decide (p = pos 0 1))
    (by simp [pos_eq_iff]) (by simp [pos_eq_iff])
  simp only [lowOut] at h1
  rw [e1, e2] at h1
  simp [pos_eq_iff, Equiv.swap_apply_def] at h1

theorem lowOut_notTriv (w : ℕ) : ¬Triv (lowOut w) := by
  intro hT
  refine triv_dep_unique hT (by simp [pos_eq_iff]) (i := pos 0 1) (j := pos 1 1)
    (z := fun p => decide (p = pos 1 0)) (c := true) (z' := fun p => decide (p = pos 0 0))
    (c' := true) ?_ ?_
  · simp only [lowOut]
    rw [low_lt (by simp [upd, Function.update_apply, pos_eq_iff])
      (by simp [upd, Function.update_apply, pos_eq_iff]),
      low_lt (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
    simp [pos_eq_iff]
  · simp only [lowOut]
    rw [low_gt (by simp [upd, Function.update_apply, pos_eq_iff])
      (by simp [upd, Function.update_apply, pos_eq_iff]),
      low_gt (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
    simp [pos_eq_iff]

/-- After fixing one top variable, the low output still depends on the other. -/
theorem lowOut_dep (w : ℕ) {t t' : Fin (2 * (w + 2))}
    (h : (t = pos 0 0 ∧ t' = pos 1 0) ∨ (t = pos 1 0 ∧ t' = pos 0 0)) :
    ¬Triv (precomp (upd t false) (lowOut w)) ∧
      ¬IndepOf t' (precomp (upd t false) (lowOut w)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · constructor
    · intro hT
      refine triv_dep_unique hT (by simp [pos_eq_iff]) (i := pos 1 0) (j := pos 0 1)
        (z := fun p => decide (p = pos 0 1)) (c := true)
        (z' := fun p => decide (p = pos 1 0)) (c' := true) ?_ ?_
      · simp only [lowOut, precomp]
        rw [low_lt (by simp [upd, Function.update_apply, pos_eq_iff])
          (by simp [upd, Function.update_apply, pos_eq_iff]),
          low_zero1 (by simp [upd, Function.update_apply, pos_eq_iff])
            (by simp [upd, Function.update_apply, pos_eq_iff])]
        simp [upd, Function.update_apply, pos_eq_iff]
      · simp only [lowOut, precomp]
        rw [low_lt (by simp [upd, Function.update_apply, pos_eq_iff])
          (by simp [upd, Function.update_apply, pos_eq_iff]),
          low_lt (by simp [upd, Function.update_apply, pos_eq_iff])
            (by simp [upd, Function.update_apply, pos_eq_iff])]
        simp [upd, Function.update_apply, pos_eq_iff]
    · intro hI
      have h1 := hI (fun p => decide (p = pos 0 1)) true
      simp only [lowOut, precomp] at h1
      rw [low_lt (by simp [upd, Function.update_apply, pos_eq_iff])
          (by simp [upd, Function.update_apply, pos_eq_iff]),
        low_zero1 (by simp [upd, Function.update_apply, pos_eq_iff])
          (by simp [upd, Function.update_apply, pos_eq_iff])] at h1
      simp [upd, Function.update_apply, pos_eq_iff] at h1
  · constructor
    · intro hT
      refine triv_dep_unique hT (by simp [pos_eq_iff]) (i := pos 0 0) (j := pos 1 1)
        (z := fun p => decide (p = pos 1 1)) (c := true)
        (z' := fun p => decide (p = pos 0 0)) (c' := true) ?_ ?_
      · simp only [lowOut, precomp]
        rw [low_gt (by simp [upd, Function.update_apply, pos_eq_iff])
          (by simp [upd, Function.update_apply, pos_eq_iff]),
          low_zero0 (by simp [upd, Function.update_apply, pos_eq_iff])]
        simp [upd, Function.update_apply, pos_eq_iff]
      · simp only [lowOut, precomp]
        rw [low_gt (by simp [upd, Function.update_apply, pos_eq_iff])
          (by simp [upd, Function.update_apply, pos_eq_iff]),
          low_gt (by simp [upd, Function.update_apply, pos_eq_iff])
            (by simp [upd, Function.update_apply, pos_eq_iff])]
        simp [upd, Function.update_apply, pos_eq_iff]
    · intro hI
      have h1 := hI (fun p => decide (p = pos 1 1)) true
      simp only [lowOut, precomp] at h1
      rw [low_gt (by simp [upd, Function.update_apply, pos_eq_iff])
          (by simp [upd, Function.update_apply, pos_eq_iff]),
        low_zero0 (by simp [upd, Function.update_apply, pos_eq_iff])] at h1
      simp [upd, Function.update_apply, pos_eq_iff] at h1

/-- Fixing both top variables and then embedding loses nothing more. -/
theorem emb_le_two (w : ℕ) (S : Finset (BF (2 * (w + 2)))) {t t' : Fin (2 * (w + 2))}
    (ht : t = pos 0 0 ∨ t = pos 1 0) (ht' : t' = pos 0 0 ∨ t' = pos 1 0) :
    N (S.image (precomp (emb0 (w + 1)))) ≤
      N ((S.image (precomp (upd t false))).image (precomp (upd t' false))) := by
  have e : S.image (precomp (emb0 (w + 1))) =
      ((S.image (precomp (upd t false))).image (precomp (upd t' false))).image
        (precomp (emb0 (w + 1))) := by
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext f z
    have e1 : upd t' false (emb0 (w + 1) z) = emb0 (w + 1) z :=
      upd_eq_self (by rcases ht' with rfl | rfl <;> simp)
    have e2 : upd t false (emb0 (w + 1) z) = emb0 (w + 1) z :=
      upd_eq_self (by rcases ht with rfl | rfl <;> simp)
    change f (emb0 (w + 1) z) = f (upd t false (upd t' false (emb0 (w + 1) z)))
    rw [e1, e2]
  rw [e]
  exact N_cmp_le (emb0 (w + 1)) (emb0_atom (w + 1)) _

/-- The top outputs, the low output and the first non-symmetric gate. -/
theorem top_data {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hW : ∀ p, IsWire S
    (fun z => sort2 (w + 2) z p)) :
    (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0)) ∈ S ∧
    (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) || z (pos 1 0)) ∈ S ∧ lowOut w ∈ S := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · have := hW (pos 0 0)
    rw [funext sort2_top0] at this
    exact this.resolve_left fun h => and_not_triv' hxy (atom_triv h)
  · have := hW (pos 1 0)
    rw [funext sort2_top1] at this
    exact this.resolve_left fun h => or_not_triv' hxy (atom_triv h)
  · exact (hW (pos 0 1)).resolve_left fun h => lowOut_notTriv w (atom_triv h)

/-! ### Proved cases of the fifth class -/

/-- **Case `|K| ≥ 4`.** If `KSet` has at least four classes, the top layer loses five. -/
theorem step5_of_K4 {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hS : SL S)
    {g : BF (2 * (w + 2))} {t t' : Fin (2 * (w + 2))}
    (hg : g ∈ S) (hgT : ¬Triv g) (hgP : ¬Sym2 (pos 0 0) (pos 1 0) g)
    (hrel : (t = pos 0 0 ∧ t' = pos 1 0) ∨ (t = pos 1 0 ∧ t' = pos 0 0))
    (hgc : Triv (precomp (upd t false) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 (pos 0 0) (pos 1 0) h ∧
      norm (precomp (upd t false) h) = norm (precomp (upd t false) g))
    (hK : 4 ≤ (KSet S (pos 0 0) (pos 1 0) g).card)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    N (S.image (precomp (emb0 (w + 1)))) + 5 ≤ N S := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  have ht : t = pos 0 0 ∨ t = pos 1 0 := by rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have ht' : t' = pos 0 0 ∨ t' = pos 1 0 := by rcases hrel with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hA := lemma_K hxy ht hg hgT hgP hgc
  obtain ⟨_, _, hoS⟩ := top_data hW
  obtain ⟨hT, hI⟩ := lowOut_dep w hrel
  have hB := Mask.drop_one (sl_cmp _ (upd_atom t false) hS) t' false
    ⟨_, Finset.mem_image_of_mem _ hoS, hT, hI⟩
  have hC := emb_le_two w S ht ht'
  omega

/-- **Case unmasked.** If after `t := false` the family is not masked at `t'` (constant
`false`), the second step loses two classes by `masking_dichotomy`: five in total. -/
theorem step5_of_unmasked {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hS : SL S)
    {g : BF (2 * (w + 2))} {t t' : Fin (2 * (w + 2))}
    (hg : g ∈ S) (hgT : ¬Triv g) (hgP : ¬Sym2 (pos 0 0) (pos 1 0) g)
    (hrel : (t = pos 0 0 ∧ t' = pos 1 0) ∨ (t = pos 1 0 ∧ t' = pos 0 0))
    (hgc : Triv (precomp (upd t false) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 (pos 0 0) (pos 1 0) h ∧
      norm (precomp (upd t false) h) = norm (precomp (upd t false) g))
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p))
    (hU : ¬Mask.Masked t' false (S.image (precomp (upd t false)))) :
    N (S.image (precomp (emb0 (w + 1)))) + 5 ≤ N S := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  have ht : t = pos 0 0 ∨ t = pos 1 0 := by rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have ht' : t' = pos 0 0 ∨ t' = pos 1 0 := by rcases hrel with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hA := lemma_K hxy ht hg hgT hgP hgc
  obtain ⟨hm, hM, hoS⟩ := top_data hW
  have h3 := three_le_card_KSet hxy hm hM hgP
  obtain ⟨hT, hI⟩ := lowOut_dep w hrel
  have hB : N ((S.image (precomp (upd t false))).image (precomp (upd t' false))) + 2 ≤
      N (S.image (precomp (upd t false))) := by
    rcases Mask.masking_dichotomy (sl_cmp _ (upd_atom t false) hS) t' false
      ⟨_, Finset.mem_image_of_mem _ hoS, hT, hI⟩ with h | h
    · exact h
    · exact absurd h hU
  have hC := emb_le_two w S ht ht'
  omega

/-! ### The open case -/

/-- **REFUTED:** `SortVsCheck.CircTest.not_twoKeyThinMaskedOpen` (TopFiveRefute.lean), from a 21-gate width-3 sorter whose top tie loses exactly 4 at both values. Kept for reference; do not use.

**OPEN (thin top, masked).** For every family `S` of `w + 2`-bit two-key sorter outputs,
every first-non-symmetric gate `g` (it reads `t ∈ {x, y}`, `t'` is the other top variable, and
`g` collapses under `t := c` for both `c`, as `first_bad` provides), if `KSet S x y g` has exactly
three classes and `S` restricted by `t := false` is masked at `t'` with constant `false`, then
peeling the top layer costs five classes. Not proved: the XOR-type masking gate `g = t ⊕ v`
and the AND-type gate whose second reader reads the other variable (notes, section 6). -/
def TwoKeyThinMaskedOpen : Prop :=
  ∀ (w : ℕ) (S : Finset (BF (2 * (w + 2)))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∀ (g : BF (2 * (w + 2))) (t t' : Fin (2 * (w + 2))), g ∈ S → ¬Triv g →
      ¬Sym2 (pos 0 0) (pos 1 0) g →
      ((t = pos 0 0 ∧ t' = pos 1 0) ∨ (t = pos 1 0 ∧ t' = pos 0 0)) →
      (∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 (pos 0 0) (pos 1 0) h ∧
        norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) →
      (KSet S (pos 0 0) (pos 1 0) g).card = 3 →
      Mask.Masked t' false (S.image (precomp (upd t false))) →
      N (S.image (precomp (emb0 (w + 1)))) + 5 ≤ N S

/-- **CONDITIONAL on `TwoKeyThinMaskedOpen`.** Peeling the top bit pair of two keys costs five
classes (`step4` with five instead of four). -/
theorem step5_of_open (H : TwoKeyThinMaskedOpen) {w : ℕ} {S : Finset (BF (2 * (w + 2)))}
    (hS : SL S) (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    N (S.image (precomp (emb0 (w + 1)))) + 5 ≤ N S := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  obtain ⟨hm, hM, hoS⟩ := top_data hW
  obtain ⟨g, hg, hgT, hgP, t, ht, hgc⟩ :=
    first_bad hS (Sym2 (pos 0 0) (pos 1 0)) (fun _ _ => rfl) sym2_op
      ⟨lowOut w, hoS, lowOut_notTriv w, lowOut_notSym w⟩
  have ht' : t = pos 0 0 ∨ t = pos 1 0 := by
    by_contra h
    simp only [not_or] at h
    exact ht fun z => by
      change z (Equiv.swap (pos 0 0) (pos 1 0) t) = z t
      rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  obtain ⟨t', hrel⟩ : ∃ t' : Fin (2 * (w + 2)), (t = pos 0 0 ∧ t' = pos 1 0) ∨ (t = pos 1 0 ∧ t' = pos 0 0) := by
    rcases ht' with h | h
    · exact ⟨pos 1 0, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨pos 0 0, Or.inr ⟨h, rfl⟩⟩
  have h3 := three_le_card_KSet hxy hm hM hgP
  by_cases hK : 4 ≤ (KSet S (pos 0 0) (pos 1 0) g).card
  · exact step5_of_K4 hS hg hgT hgP hrel (hgc false) hK hW
  · by_cases hMk : Mask.Masked t' false (S.image (precomp (upd t false)))
    · exact H w S hS hW g t t' hg hgT hgP hrel hgc (by omega) hMk
    · exact step5_of_unmasked hS hg hgT hgP hrel (hgc false) hW hMk

/-- **CONDITIONAL on `TwoKeyThinMaskedOpen`.** One more bit pair costs five classes. -/
theorem twoKeyN_succ5_of_open (H : TwoKeyThinMaskedOpen) {w B : ℕ} (h : TwoKeyN (w + 1) B) :
    TwoKeyN (w + 2) (B + 5) := by
  intro S hS hW
  have h5 := step5_of_open H hS hW
  have ih := h (S.image (precomp (emb0 (w + 1)))) (sl_cmp _ (emb0_atom (w + 1)) hS) (by
    intro p
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    have e : (fun z => sort2 (w + 1) z (pos i j)) =
        precomp (emb0 (w + 1)) (fun z => sort2 (w + 2) z (pos i j.succ)) := by
      funext z; exact (sort2_emb0 (w + 1) z i j).symm
    rw [e]
    exact isWire_cmp _ (emb0_atom (w + 1)) (hW _))
  omega

/-- **CONDITIONAL on `TwoKeyThinMaskedOpen`.** The width step for two keys costs five. -/
theorem widthStep_two_five_of_open (H : TwoKeyThinMaskedOpen) : WidthStep 2 5 := by
  intro w B hw h
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  exact twoKeyN_iff.2 (twoKeyN_succ5_of_open H (twoKeyN_iff.1 h))

/-- **CONDITIONAL on `TwoKeyThinMaskedOpen`.** Two keys of `w ≥ 2` bits: `5 * w - 3` classes. -/
theorem sortFamBound_two_5w (H : TwoKeyThinMaskedOpen) {w : ℕ} (hw : 2 ≤ w) :
    SortFamBound 2 w (5 * w - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, w = 2 + k := ⟨w - 2, by omega⟩
  have := sortFamBound_add (widthStep_two_five_of_open H) (by omega) sortFamBound_two_two k
  rwa [show 7 + k * 5 = 5 * (2 + k) - 3 by omega] at this

end SortVsCheck
