module

public import SortVsCheck.Cell33Theta
public import SortVsCheck.TwoKeyFive

/-!
# The cell `(3, n)`: towards `WidthStep 3 8`

Proved here (see `data/cell33/EIGHT.md`):

* `last_two5` / `last_two5_first`: the generic five-kill step for an arbitrary family and a pair of
  variables `x, y` (the two-key step of `TwoKeyFive`, with `lowOut` replaced by `hx, hy`), proved when
  `|KSet| ≥ 4` or the residual is unmasked;
* `claimB8_kill`: a single top fixing with kill `≥ 4` gives a top-layer peel of cost `8`;
* `peel_eight_of_three`: a single top fixing with kill `≥ 3` gives a peel of cost `8`, CONDITIONAL
  on `ThinMaskedOpen3`;
* `widthStep_three_eight_of`, `strictSeparation_three_all_of`: the conditional assembly, which also
  needs `L8Theta`.

`ThinMaskedOpen3` is FALSE (see its docstring); `L8Theta` is proved (`Cell33EightRest.lean`).
The live conditional route is `Cell33ThinFix.lean`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-! ### The generic five-kill step -/

/-- **Generic five-kill step.**  Under the hypotheses of `last_two`, with `g` the first
non-symmetric gate reading `t ∈ {x, y}` (`t'` the other variable), if `|KSet S x y g| ≥ 4` or the
family `S | t := 0` is not masked at `t'`, then fixing `x` and `y` to `0` loses five classes. -/
theorem last_two5 {m : ℕ} {S : Finset (BF m)} (hS : SL S) {x y : Fin m} (hxy : x ≠ y)
    (hm : (fun z : Fin m → Bool => z x && z y) ∈ S)
    (hM : (fun z : Fin m → Bool => z x || z y) ∈ S)
    (hx : ∃ f ∈ S.image (precomp (upd y false)), ¬Triv f ∧ ¬IndepOf x f)
    (hy : ∃ f ∈ S.image (precomp (upd x false)), ¬Triv f ∧ ¬IndepOf y f)
    {g : BF m} {t t' : Fin m} (hg : g ∈ S) (hgT : ¬Triv g) (hgP : ¬Sym2 x y g)
    (hrel : (t = x ∧ t' = y) ∨ (t = y ∧ t' = x))
    (hgc : Triv (precomp (upd t false) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 x y h ∧
      norm (precomp (upd t false) h) = norm (precomp (upd t false) g))
    (hcase : 4 ≤ (KSet S x y g).card ∨ ¬Mask.Masked t' false (S.image (precomp (upd t false)))) :
    N ((S.image (precomp (upd x false))).image (precomp (upd y false))) + 5 ≤ N S := by
  have ht : t = x ∨ t = y := by rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hA := lemma_K hxy ht hg hgT hgP hgc
  have h3 := three_le_card_KSet hxy hm hM hgP
  have hSt := sl_cmp _ (upd_atom t false) hS
  have hex' : ∃ f ∈ S.image (precomp (upd t false)), ¬Triv f ∧ ¬IndepOf t' f := by
    rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hy
    · exact hx
  have hB : N ((S.image (precomp (upd t false))).image (precomp (upd t' false))) + 1 ≤
      N (S.image (precomp (upd t false))) ∧
      (¬Mask.Masked t' false (S.image (precomp (upd t false))) →
        N ((S.image (precomp (upd t false))).image (precomp (upd t' false))) + 2 ≤
          N (S.image (precomp (upd t false)))) := by
    refine ⟨Mask.drop_one hSt t' false hex', fun hU => ?_⟩
    rcases Mask.masking_dichotomy hSt t' false hex' with h | h
    · exact h
    · exact absurd h hU
  have e : N ((S.image (precomp (upd t false))).image (precomp (upd t' false))) =
      N ((S.image (precomp (upd x false))).image (precomp (upd y false))) := by
    rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [image_upd_comm S hxy]
  rcases hcase with hK | hU
  · have := hB.1
    omega
  · have := hB.2 hU
    omega

/-- The first non-symmetric gate: data feeding `last_two5`. -/
theorem last_two5_first {m : ℕ} {S : Finset (BF m)} (hS : SL S) {x y : Fin m}
    (hex : ∃ o ∈ S, ¬Triv o ∧ ¬Sym2 x y o) :
    ∃ (g : BF m) (t t' : Fin m), g ∈ S ∧ ¬Triv g ∧ ¬Sym2 x y g ∧
      ((t = x ∧ t' = y) ∨ (t = y ∧ t' = x)) ∧
      ∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 x y h ∧
        norm (precomp (upd t c) h) = norm (precomp (upd t c) g) := by
  obtain ⟨g, hg, hgT, hgP, t, ht, hgc⟩ := first_bad hS (Sym2 x y) (fun _ _ => rfl) sym2_op hex
  have ht' : t = x ∨ t = y := by
    by_contra h
    simp only [not_or] at h
    exact ht fun z => by
      change z (Equiv.swap x y t) = z t
      rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  rcases ht' with h | h
  · exact ⟨g, t, y, hg, hgT, hgP, Or.inl ⟨h, rfl⟩, hgc⟩
  · exact ⟨g, t, x, hg, hgT, hgP, Or.inr ⟨h, rfl⟩, hgc⟩

/-! ### Peeling with a kill of `k` at one top, then `4` or `5` more -/

theorem univ_erase_pair : ∀ i a b : Fin 3, a ≠ b → i ≠ a → i ≠ b →
    (Finset.univ : Finset (Fin 3)).erase i = {a, b} := by decide

theorem zero_pair_eq {w : ℕ} (S : Finset (BF (3 * (w + 2)))) {i a b : Fin 3}
    (hR : (Finset.univ : Finset (Fin 3)).erase i = {a, b}) :
    S.image (precomp (zero ({a, b} : Finset (Fin 3)))) =
      S.image (precomp (upd (pos i 0) false)) := by
  have e1 : S.image (precomp (zero (Finset.univ : Finset (Fin 3)))) = S := by
    have : precomp (zero (Finset.univ : Finset (Fin 3))) = (id : BF (3 * (w + 2)) → _) := by
      funext f z
      change f (zero Finset.univ z) = f z
      rw [zero_univ]
    rw [this, Finset.image_id]
  have e2 := image_zero_upd S (Finset.univ : Finset (Fin 3)) i
  rw [e1, hR] at e2
  exact e2.symm

/-- Peel from a kill `j` at the top `i` and a kill `k` when the other two are then fixed. -/
theorem peel_three_of_two {w j k : ℕ} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) {i a b : Fin 3}
    (hR : (Finset.univ : Finset (Fin 3)).erase i = {a, b})
    (h1 : N (S.image (precomp (upd (pos i 0) false))) + j ≤ N S)
    (h2 : N (((S.image (precomp (upd (pos i 0) false))).image (precomp (upd (pos a 0) false))).image
        (precomp (upd (pos b 0) false))) + k ≤ N (S.image (precomp (upd (pos i 0) false)))) :
    Peel 3 w (j + k) S := by
  have hz : S.image (precomp (zero (∅ : Finset (Fin 3)))) =
      ((S.image (precomp (upd (pos i 0) false))).image (precomp (upd (pos a 0) false))).image
        (precomp (upd (pos b 0) false)) := by
    rw [← zero_pair_eq S hR, image_zero_upd, image_zero_upd]
    have : (({a, b} : Finset (Fin 3)).erase a).erase b = ∅ := by
      ext t; simp; tauto
    rw [this]
  refine peel_of_zero hF hS hW ?_
  rw [hz]
  omega

/-- Generalised `claimB_zero`: a kill `k` at one top, then `4` more. -/
theorem claimB_zero_k {w k : ℕ} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (i : Fin 3)
    (hk : N (S.image (precomp (upd (pos i 0) false))) + k ≤ N S) : Peel 3 w (k + 4) S := by
  obtain ⟨a, b, hab, hR⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] :
      (Finset.univ.erase i).card = 2)
  have hb := base_two (by omega) hF hS hW hab
  have e2 := zero_pair_eq S hR
  refine peel_of_zero hF hS hW ?_
  have := hb
  rw [e2] at this
  omega

/-- **Claim-B-8 (generalised).** If fixing one top bit to `c` loses `≥ k` classes, the top layer
peels at cost `k + 4`. -/
theorem claimB_kill_k {w k : ℕ} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (i : Fin 3) (c : Bool)
    (hk : N (S.image (precomp (upd (pos i 0) c))) + k ≤ N S) : Peel 3 w (k + 4) S := by
  cases c
  · exact claimB_zero_k hF hS hW i hk
  · refine peel_dual (claimB_zero_k hF.dualSort (sl_dual hS) ?_ i ?_)
    · intro p
      obtain ⟨i', j, rfl⟩ := pos_surjective p
      rw [dualSort_wire]
      exact isWire_dual (hW _)
    · have e := N_image_upd_dual S (pos i 0) true
      have e2 := N_dual S
      simp only [Bool.not_true] at e
      omega

/-- **Claim-B-8.** If some top `i` and constant `c` have single-fixing kill `≥ 4`, the top-layer
peel kills `≥ 8`. -/
theorem claimB8_kill {w : ℕ} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (i : Fin 3) (c : Bool)
    (hk : N (S.image (precomp (upd (pos i 0) c))) + 4 ≤ N S) : Peel 3 w 8 S :=
  claimB_kill_k hF hS hW i c hk

/-! ### The open thin masked case for three keys -/

/-- **FALSE AS STATED** (counterexample: the mux lift `data/isomask_h3/lift_3_3_1_i0.json`, kill `4`;
its single fixing `top_0 := 0` kills `657`). Corrected, open: `ThinMaskedOpen3S`, `ThinMaskedSmall`
(`Cell33ThinFix.lean`). Original text: **(thin masked, three keys).**  Let `S` be a family of `3 (w+2)`-bit sorter outputs,
`i, a, b` the three keys, `S2 = S | top_i := 0`, `x = top_a`, `y = top_b`.  Let `g` be a gate of
`S2` that is not symmetric in `(x, y)`, reads `t ∈ {x, y}` (`t'` the other) and collapses under
`t := c` for both `c` (as `first_bad` provides).  If `KSet S2 x y g` has exactly three classes and
`S2 | t := 0` is masked at `t'` with constant `false`, then fixing `x` and `y` too costs five
classes.  Hypothesis: the single fixing `top_i := 0` kills `≥ 3` (without it the statement is
false: blockzero masked sorters `sorter_3_3_1/2` violate it, found by the two-key lead).  (The
case `top_i := 1` is the dual.)  Not proved. -/
def ThinMaskedOpen3 : Prop :=
  ∀ (w : ℕ) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
    (S : Finset (BF (3 * (w + 2)))), IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    ∀ (i a b : Fin 3), a ≠ b → i ≠ a → i ≠ b →
    N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S →
    ∀ (S2 : Finset (BF (3 * (w + 2)))), S2 = S.image (precomp (upd (pos i 0) false)) →
    ∀ (g : BF (3 * (w + 2))) (t t' : Fin (3 * (w + 2))), g ∈ S2 → ¬Triv g →
      ¬Sym2 (pos a 0) (pos b 0) g →
      ((t = pos a 0 ∧ t' = pos b 0) ∨ (t = pos b 0 ∧ t' = pos a 0)) →
      (∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S2, ¬Triv h ∧ Sym2 (pos a 0) (pos b 0) h ∧
        norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) →
      (KSet S2 (pos a 0) (pos b 0) g).card = 3 →
      Mask.Masked t' false (S2.image (precomp (upd t false))) →
      N ((S2.image (precomp (upd (pos a 0) false))).image (precomp (upd (pos b 0) false))) + 5
        ≤ N S2

/-- The five facts `last_two` needs, for the family `S | top_i := 0` (from `base_two`). -/
theorem two_data {w : ℕ} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) {i a b : Fin 3} (hab : a ≠ b)
    (hR : (Finset.univ : Finset (Fin 3)).erase i = {a, b}) :
    (fun z : Fin (3 * (w + 2)) → Bool => z (pos a 0) && z (pos b 0)) ∈
        S.image (precomp (upd (pos i 0) false)) ∧
    (fun z : Fin (3 * (w + 2)) → Bool => z (pos a 0) || z (pos b 0)) ∈
        S.image (precomp (upd (pos i 0) false)) ∧
    (∃ o ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv o ∧ ¬Sym2 (pos a 0) (pos b 0) o) ∧
    (∃ f ∈ (S.image (precomp (upd (pos i 0) false))).image (precomp (upd (pos b 0) false)),
        ¬Triv f ∧ ¬IndepOf (pos a 0) f) ∧
    (∃ f ∈ (S.image (precomp (upd (pos i 0) false))).image (precomp (upd (pos a 0) false)),
        ¬Triv f ∧ ¬IndepOf (pos b 0) f) := by
  have hn : 2 ≤ 3 := by omega
  let lst : Fin 3 := ⟨2, by omega⟩
  have hlst : (lst : ℕ) + 1 = 3 := by simp only [lst]
  have hWR : ∀ (R : Finset (Fin 3)) p,
      IsWire (S.image (precomp (zero R))) (precomp (zero R) (fun z => F z p)) := fun R p =>
    isWire_cmp _ (zero_atom R) (hW p)
  have hxy : (pos a 0 : Fin (3 * (w + 2))) ≠ pos b 0 := fun h => hab (pos_injective h).1
  have ha : a ∈ ({a, b} : Finset (Fin 3)) := by simp
  have hb : b ∈ ({a, b} : Finset (Fin 3)) := by simp
  rw [← zero_pair_eq S hR]
  have hoT := fun (R : Finset (Fin 3)) (c : Fin 3) (hc : c ∈ R) =>
    hF.low_dep hn lst hlst R hc
  have hoS : ∀ (R : Finset (Fin 3)) (c : Fin 3), c ∈ R →
      precomp (zero R) (fun z => F z (pos lst 1)) ∈ S.image (precomp (zero R)) :=
    fun R c hc => (hWR R (pos lst 1)).resolve_left fun h => (hoT R c hc).1 (atom_triv h)
  refine ⟨?_, ?_, ⟨_, hoS _ a ha, (hoT _ a ha).1, hF.low_nonsym lst hlst _ ha hb hab⟩, ?_, ?_⟩
  · have := hWR {a, b} (pos ⟨3 - 2, by omega⟩ 0)
    have e : precomp (zero {a, b}) (fun z => F z (pos ⟨3 - 2, by omega⟩ 0)) =
        fun z : Fin (3 * (w + 2)) → Bool => z (pos a 0) && z (pos b 0) := by
      funext z
      change F (zero {a, b} z) _ = _
      rw [hF.top_and {a, b} _ (by rw [Finset.card_pair hab])]
      simp
    rw [e] at this
    exact this.resolve_left fun h => and_not_triv' hxy (atom_triv h)
  · have := hWR {a, b} (pos lst 0)
    have e : precomp (zero {a, b}) (fun z => F z (pos lst 0)) =
        fun z : Fin (3 * (w + 2)) → Bool => z (pos a 0) || z (pos b 0) := by
      funext z
      change F (zero {a, b} z) _ = _
      rw [hF.top_or {a, b} _ hlst]
      simp
    rw [e] at this
    exact this.resolve_left fun h => or_not_triv' hxy (atom_triv h)
  · rw [image_zero_upd]
    have : a ∈ ({a, b} : Finset (Fin 3)).erase b := Finset.mem_erase.2 ⟨hab, ha⟩
    exact ⟨_, hoS _ a this, hoT _ a this⟩
  · rw [image_zero_upd]
    have : b ∈ ({a, b} : Finset (Fin 3)).erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
    exact ⟨_, hoS _ b this, hoT _ b this⟩

/-- Five more after one top is fixed to `0`, conditional on `ThinMaskedOpen3`. -/
theorem five_of_three (H : ThinMaskedOpen3) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) {i a b : Fin 3} (hab : a ≠ b) (hia : i ≠ a)
    (hib : i ≠ b) (hk : N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S) :
    N (((S.image (precomp (upd (pos i 0) false))).image (precomp (upd (pos a 0) false))).image
        (precomp (upd (pos b 0) false))) + 5 ≤ N (S.image (precomp (upd (pos i 0) false))) := by
  have hR := univ_erase_pair i a b hab hia hib
  obtain ⟨hm, hM, hex, hx, hy⟩ := two_data hF hS hW hab hR
  have hxy : (pos a 0 : Fin (3 * (w + 2))) ≠ pos b 0 := fun h => hab (pos_injective h).1
  have hS2 := sl_cmp _ (upd_atom (pos i 0) false) hS
  obtain ⟨g, t, t', hg, hgT, hgP, hrel, hgc⟩ := last_two5_first hS2 hex
  have h3 := three_le_card_KSet hxy hm hM hgP
  by_cases hK : 4 ≤ (KSet (S.image (precomp (upd (pos i 0) false))) (pos a 0) (pos b 0) g).card
  · exact last_two5 hS2 hxy hm hM hx hy hg hgT hgP hrel (hgc false) (Or.inl hK)
  · by_cases hMk : Mask.Masked t' false
        ((S.image (precomp (upd (pos i 0) false))).image (precomp (upd t false)))
    · exact H w F S hF hS hW i a b hab hia hib hk _ rfl g t t' hg hgT hgP hrel hgc (by omega) hMk
    · exact last_two5 hS2 hxy hm hM hx hy hg hgT hgP hrel (hgc false) (Or.inr hMk)

/-- Peel of cost `8` from a single-fixing kill `≥ 3` at `c = 0`. -/
theorem peel_eight_zero (H : ThinMaskedOpen3) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (i : Fin 3)
    (hk : N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S) : Peel 3 w 8 S := by
  obtain ⟨a, b, hab, hR⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] :
      (Finset.univ.erase i).card = 2)
  have hia : i ≠ a := fun h => by
    have : a ∈ (Finset.univ : Finset (Fin 3)).erase i := by rw [hR]; simp
    exact (Finset.mem_erase.1 this).1 h.symm
  have hib : i ≠ b := fun h => by
    have : b ∈ (Finset.univ : Finset (Fin 3)).erase i := by rw [hR]; simp
    exact (Finset.mem_erase.1 this).1 h.symm
  exact peel_three_of_two hF hS hW hR hk (five_of_three H hF hS hW hab hia hib hk)

/-- **Item 1.**  Conditional on `ThinMaskedOpen3`, a single-fixing kill `≥ 3` (any top, any
constant) gives a peel of cost `8` (`3 + 5`; `c = 1` by duality). -/
theorem peel_eight_of_three (H : ThinMaskedOpen3) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (i : Fin 3) (c : Bool)
    (hk : N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S) : Peel 3 w 8 S := by
  cases c
  · exact peel_eight_zero H hF hS hW i hk
  · refine peel_dual (peel_eight_zero H hF.dualSort (sl_dual hS) ?_ i ?_)
    · intro p
      obtain ⟨i', j, rfl⟩ := pos_surjective p
      rw [dualSort_wire]
      exact isWire_dual (hW _)
    · have e := N_image_upd_dual S (pos i 0) true
      have e2 := N_dual S
      simp only [Bool.not_true] at e
      omega

/-! ### The THETA lemma `L8` and the assembly -/

/-- **OPEN (EIGHT.md, L8).**  Under the THETA hypothesis (no single top fixing kills `3`), some
constant `c` makes the three-top substitution `Zc` kill `≥ 8` classes (`Theta.theta_kill` gives 7). -/
def L8Theta : Prop :=
  ∀ (w : ℕ) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
    (S : Finset (BF (3 * (w + 2)))), IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    (∀ (i : Fin 3) (c : Bool), ¬ (N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S)) →
    ∃ c : Bool, N (S.image (precomp (Theta.Zc (Theta.TtS w) c))) + 8 ≤ N S

theorem peel_eight_of_L8 (H : L8Theta) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    (hsmall : ∀ (i : Fin 3) (c : Bool), ¬ (N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S)) :
    Peel 3 w 8 S := by
  obtain ⟨c, hc⟩ := H w F S hF hS hW hsmall
  cases c
  · refine peel_of_zero hF hS hW ?_
    rw [Theta.zero_eq_Zc]
    exact hc
  · refine peel_dual (peel_of_zero hF.dualSort (sl_dual hS) ?_ ?_)
    · intro p
      obtain ⟨i', j, rfl⟩ := pos_surjective p
      rw [dualSort_wire]
      exact isWire_dual (hW _)
    · rw [Theta.zero_eq_Zc]
      have e := Theta.N_Zc_dual S (Theta.TtS w) true
      have e2 := N_dual S
      simp only [Bool.not_true] at e
      omega

/-- The case split: kill `≥ 4` at one top (Claim-B-8), else kill `≥ 3` at one top (`last_two5`
and `ThinMaskedOpen3`), else all single kills `≤ 2` (`L8Theta`). -/
theorem peel_eight_of (H1 : ThinMaskedOpen3) (H2 : L8Theta) {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) {S : Finset (BF (3 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) : Peel 3 w 8 S := by
  by_cases h4 : ∃ (i : Fin 3) (c : Bool), N (S.image (precomp (upd (pos i 0) c))) + 4 ≤ N S
  · obtain ⟨i, c, hk⟩ := h4
    exact claimB8_kill hF hS hW i c hk
  · by_cases h3 : ∃ (i : Fin 3) (c : Bool), N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S
    · obtain ⟨i, c, hk⟩ := h3
      exact peel_eight_of_three H1 hF hS hW i c hk
    · exact peel_eight_of_L8 H2 hF hS hW fun i c h' => h3 ⟨i, c, h'⟩

/-- **ThinMaskedOpen3 is FALSE** (H3 lift, `data/isomask_h3/`; see `Cell33ThinFix.lean`), so this is vacuous. `ThinMaskedOpen3` and `L8Theta` give a bit layer cost of `8` for three keys. -/
theorem widthStep_three_eight_of (H1 : ThinMaskedOpen3) (H2 : L8Theta) : WidthStep 3 8 := by
  intro w B hw hB S F hF hS hW
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  obtain ⟨S', G, hG, hS', hW', hN⟩ := peel_eight_of H1 H2 hF hS hW
  have := hB S' G hG hS' hW'
  omega

/-- **ThinMaskedOpen3 is FALSE** (H3 lift, `data/isomask_h3/`; see `Cell33ThinFix.lean`), so this is vacuous. Strict separation for three keys at every width `≥ 2`. -/
theorem strictSeparation_three_all_of (H1 : ThinMaskedOpen3) (H2 : L8Theta) (k : ℕ) :
    StrictSeparation 3 (2 + k) :=
  strictSeparation_three_of_step (widthStep_three_eight_of H1 H2) k

end SortVsCheck
