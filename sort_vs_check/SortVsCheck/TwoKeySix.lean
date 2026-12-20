module

public import SortVsCheck.TwoKeyBase8
public import SortVsCheck.KeyZero
public import SortVsCheck.TopTie

/-!
# Two keys, slope 6: the low-pair restriction and combined families

Fix the LOW bit pair of the two `m + 1`-bit keys: `a_low := 0`, `b_low := 1`
(bit indices are most significant first, so the low bit is index `m`).  Then

* `[a ≤ b] = [a' ≤ b']` for the upper `m` bits `a', b'` (`LE_embL`);
* the outputs at the upper bits are exactly the `m`-bit sorter of `a', b'`
  (`sort2_embL_castSucc`);
* the low output of the minimum is `¬ LE m` and the low output of the maximum is `LE m`
  (`sort2_embL_min_low`, `sort2_embL_max_low`).

So the restriction of a family containing the `(m+1)`-bit sorter contains BOTH the `m`-bit sorter
and the comparison `LE m` over its own `2m` inputs: a *combined family* (`CombBound`).

Proved here (no `sorry`, no axiom, no `native_decide`):
* the restriction lemma (`restrict_embL`), a kill of one class (`kill_embL_one`) and hence
  `CombBound m G → SortFamBound 2 (m+1) (G + 1)` (`sortFamBound_of_comb`);
* the combined family under the top pair (`comb_succ_top`: `+4`, from `step4`) and under the low
  pair (`comb_succ_low`: `+2`, the classes `min_low, max_low, LE` merge);
* the conditional statements: `CombTopTie6` (open `Prop`) gives slope 6 for combined families
  (`combBound_of_topTie6`) and `SortFamBound 2 m` with slope 6 (`sortFamBound_slope6_of_topTie6`).
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-! ### The low-pair embedding -/

/-- Append a low bit `0` to the first key and `1` to the second key. -/
def embL (m : ℕ) (z : Fin (2 * m) → Bool) : Fin (2 * (m + 1)) → Bool :=
  ofKeys fun i => Fin.snoc (α := fun _ => Bool) (key z i) (decide (i = 1))

@[simp] theorem embL_castSucc (m : ℕ) (z : Fin (2 * m) → Bool) (i : Fin 2) (j : Fin m) :
    embL m z (pos i j.castSucc) = z (pos i j) := by
  simp [embL, key]

@[simp] theorem embL_last (m : ℕ) (z : Fin (2 * m) → Bool) (i : Fin 2) :
    embL m z (pos i (Fin.last m)) = decide (i = 1) := by
  simp [embL]

theorem embL_atom (m : ℕ) (p : Fin (2 * (m + 1))) : Atom (fun z => embL m z p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  cases j using Fin.lastCases with
  | last => exact Or.inl ⟨decide (i = 1), by funext z; simp⟩
  | cast j => exact Or.inr ⟨pos i j, by funext z; simp⟩

theorem val_key_embL (m : ℕ) (z : Fin (2 * m) → Bool) (i : Fin 2) :
    val (key (embL m z) i) = 2 * val (key z i) + (decide (i = 1)).toNat := by
  show 2 * val (fun j : Fin m => key (embL m z) i j.castSucc) +
    (key (embL m z) i (Fin.last m)).toNat = _
  simp [key]
  rfl

theorem LE_embL (m : ℕ) (z : Fin (2 * m) → Bool) : LE (m + 1) (embL m z) = LE m z := by
  unfold LE
  rw [val_key_embL, val_key_embL]
  simp only [Fin.isValue, decide_eq_decide]
  simp
  omega

theorem sort2_embL_castSucc (m : ℕ) (z : Fin (2 * m) → Bool) (i : Fin 2) (j : Fin m) :
    sort2 (m + 1) (embL m z) (pos i j.castSucc) = sort2 m z (pos i j) := by
  rcases le_or_gt (val (key z 0)) (val (key z 1)) with h | h
  · have h' : val (key (embL m z) 0) ≤ val (key (embL m z) 1) := by
      rw [val_key_embL, val_key_embL]; simp; omega
    rw [sort2_of_le h', sort2_of_le h, embL_castSucc]
  · have h' : val (key (embL m z) 1) < val (key (embL m z) 0) := by
      rw [val_key_embL, val_key_embL]; simp; omega
    rw [sort2_of_gt h', sort2_of_gt h, embL_castSucc]

theorem sort2_embL_min_low (m : ℕ) (z : Fin (2 * m) → Bool) :
    sort2 (m + 1) (embL m z) (pos 0 (Fin.last m)) = !LE m z := by
  rcases le_or_gt (val (key z 0)) (val (key z 1)) with h | h
  · have h' : val (key (embL m z) 0) ≤ val (key (embL m z) 1) := by
      rw [val_key_embL, val_key_embL]; simp; omega
    rw [sort2_of_le h']
    simp [LE, h]
  · have h' : val (key (embL m z) 1) < val (key (embL m z) 0) := by
      rw [val_key_embL, val_key_embL]; simp; omega
    rw [sort2_of_gt h']
    simp [LE, not_le.2 h]

theorem sort2_embL_max_low (m : ℕ) (z : Fin (2 * m) → Bool) :
    sort2 (m + 1) (embL m z) (pos 1 (Fin.last m)) = LE m z := by
  rcases le_or_gt (val (key z 0)) (val (key z 1)) with h | h
  · have h' : val (key (embL m z) 0) ≤ val (key (embL m z) 1) := by
      rw [val_key_embL, val_key_embL]; simp; omega
    rw [sort2_of_le h']
    simp [LE, h]
  · have h' : val (key (embL m z) 1) < val (key (embL m z) 0) := by
      rw [val_key_embL, val_key_embL]; simp; omega
    rw [sort2_of_gt h']
    simp [LE, not_le.2 h]


/-! ### Low bits other than `(0, 1)` (used to show dependence) -/

/-- Append the low bits `x` (first key) and `y` (second key). -/
def embL2 (m : ℕ) (x y : Bool) (z : Fin (2 * m) → Bool) : Fin (2 * (m + 1)) → Bool :=
  ofKeys fun i => Fin.snoc (α := fun _ => Bool) (key z i) (if i = 0 then x else y)

theorem embL_eq (m : ℕ) : embL m = embL2 m false true := by
  funext z
  unfold embL embL2
  congr 1
  funext i
  fin_cases i <;> simp

theorem embL2_castSucc (m : ℕ) (x y : Bool) (z : Fin (2 * m) → Bool) (i : Fin 2) (j : Fin m) :
    embL2 m x y z (pos i j.castSucc) = z (pos i j) := by
  simp [embL2, key]

theorem embL2_last (m : ℕ) (x y : Bool) (z : Fin (2 * m) → Bool) (i : Fin 2) :
    embL2 m x y z (pos i (Fin.last m)) = if i = 0 then x else y := by
  simp [embL2]

theorem val_key_embL2 (m : ℕ) (x y : Bool) (z : Fin (2 * m) → Bool) (i : Fin 2) :
    val (key (embL2 m x y z) i) = 2 * val (key z i) + (if i = 0 then x else y).toNat := by
  show 2 * val (fun j : Fin m => key (embL2 m x y z) i j.castSucc) +
    (key (embL2 m x y z) i (Fin.last m)).toNat = _
  simp only [key, embL2_castSucc, embL2_last]
  rfl

theorem upd_low0 (m : ℕ) (x y c : Bool) (z : Fin (2 * m) → Bool) :
    upd (pos 0 (Fin.last m)) c (embL2 m x y z) = embL2 m c y z := by
  funext p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  cases j using Fin.lastCases with
  | last =>
    by_cases hi : i = 0
    · subst hi; simp [embL2_last]
    · rw [upd_ne (fun h => hi (pos_injective h).1) c, embL2_last, embL2_last]
      simp [hi]
  | cast j =>
    rw [upd_ne (fun h => Fin.castSucc_ne_last j (pos_injective h).2) c, embL2_castSucc,
      embL2_castSucc]

theorem upd_low1 (m : ℕ) (x y c : Bool) (z : Fin (2 * m) → Bool) :
    upd (pos 1 (Fin.last m)) c (embL2 m x y z) = embL2 m x c z := by
  funext p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  cases j using Fin.lastCases with
  | last =>
    by_cases hi : i = 1
    · subst hi; simp [embL2_last]
    · have hi0 : i = 0 := by fin_cases i <;> simp_all
      subst hi0
      rw [upd_ne (fun h => hi (pos_injective h).1) c, embL2_last, embL2_last]
      simp
  | cast j =>
    rw [upd_ne (fun h => Fin.castSucc_ne_last j (pos_injective h).2) c, embL2_castSucc,
      embL2_castSucc]

/-- On the all-false upper bits, the sorter with `x ≤ y` leaves the low bits where they are. -/
theorem sort2_embL2_zero (m : ℕ) (x y : Bool) (hxy : x.toNat ≤ y.toNat) (i : Fin 2) :
    sort2 (m + 1) (embL2 m x y (fun _ => false)) (pos i (Fin.last m)) =
      if i = 0 then x else y := by
  have h : val (key (embL2 m x y (fun _ => false)) 0) ≤
      val (key (embL2 m x y (fun _ => false)) 1) := by
    rw [val_key_embL2, val_key_embL2]
    have : ∀ i : Fin 2, val (key (fun _ : Fin (2 * m) => false) i) = 0 :=
      fun i => val_eq_zero (fun j => rfl)
    simp only [this]
    simpa using hxy
  rw [sort2_of_le h, embL2_last]

/-! ### Non-triviality -/

theorem not_triv_LE {m : ℕ} (hm : 1 ≤ m) : ¬Triv (LE m) := by
  obtain ⟨v, rfl⟩ : ∃ v, m = v + 1 := ⟨m - 1, by omega⟩
  exact (ch_LE_four v).not_triv (by norm_num) (by omega)

/-- The low output bit of the minimum. -/
def minLow (m : ℕ) : BF (2 * (m + 1)) := fun z => sort2 (m + 1) z (pos 0 (Fin.last m))

/-- The low output bit of the maximum. -/
def maxLow (m : ℕ) : BF (2 * (m + 1)) := fun z => sort2 (m + 1) z (pos 1 (Fin.last m))

theorem precomp_embL_minLow (m : ℕ) : precomp (embL m) (minLow m) = fun z => !LE m z :=
  funext fun z => sort2_embL_min_low m z

theorem precomp_embL_maxLow (m : ℕ) : precomp (embL m) (maxLow m) = LE m :=
  funext fun z => sort2_embL_max_low m z

theorem not_triv_minLow {m : ℕ} (hm : 1 ≤ m) : ¬Triv (minLow m) := fun h => by
  have := triv_cmp (embL m) (embL_atom m) h
  rw [precomp_embL_minLow] at this
  exact not_triv_LE hm (triv_not_iff.1 this)

theorem not_triv_maxLow {m : ℕ} (hm : 1 ≤ m) : ¬Triv (maxLow m) := fun h => by
  have := triv_cmp (embL m) (embL_atom m) h
  rw [precomp_embL_maxLow] at this
  exact not_triv_LE hm this

theorem not_indep_minLow (m : ℕ) : ¬IndepOf (pos 0 (Fin.last m)) (minLow m) := by
  intro h
  have := h (embL2 m true true (fun _ => false)) false
  simp only [minLow, upd_low0] at this
  rw [sort2_embL2_zero m false true (by simp), sort2_embL2_zero m true true (by simp)] at this
  simp at this

theorem not_indep_maxLow (m : ℕ) :
    ¬IndepOf (pos 1 (Fin.last m)) (precomp (upd (pos 0 (Fin.last m)) false) (maxLow m)) := by
  intro h
  have := h (embL2 m false false (fun _ => false)) true
  simp only [precomp, maxLow, upd_low1, upd_low0] at this
  rw [sort2_embL2_zero m false true (by simp), sort2_embL2_zero m false false (by simp)] at this
  simp at this

theorem minLow_mem {m : ℕ} (hm : 1 ≤ m) {S : Finset (BF (2 * (m + 1)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (m + 1) z p)) : minLow m ∈ S :=
  (hW (pos 0 (Fin.last m))).resolve_left fun ha => not_triv_minLow hm (atom_triv ha)

theorem maxLow_mem {m : ℕ} (hm : 1 ≤ m) {S : Finset (BF (2 * (m + 1)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (m + 1) z p)) : maxLow m ∈ S :=
  (hW (pos 1 (Fin.last m))).resolve_left fun ha => not_triv_maxLow hm (atom_triv ha)

/-! ### The restriction lemma -/

/-- Every straight-line family containing the `m`-bit two-key sorter outputs AND the comparison
`LE m`, over the `2 m` inputs. -/
def CombBound (m B : ℕ) : Prop :=
  ∀ S : Finset (BF (2 * m)), SL S → (∀ p, IsWire S (fun z => sort2 m z p)) →
    IsWire S (LE m) → B ≤ N S

/-- **The low-pair restriction.** Fixing the low bit pair to `(0, 1)` turns a family containing
the `(m+1)`-bit sorter into a family containing the `m`-bit sorter and `LE m`. -/
theorem restrict_embL {m : ℕ} {S : Finset (BF (2 * (m + 1)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (m + 1) z p)) :
    SL (S.image (precomp (embL m))) ∧
      (∀ p, IsWire (S.image (precomp (embL m))) (fun z => sort2 m z p)) ∧
      IsWire (S.image (precomp (embL m))) (LE m) := by
  refine ⟨sl_cmp _ (embL_atom m) hS, ?_, ?_⟩
  · intro p
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    have e : (fun z => sort2 m z (pos i j)) =
        precomp (embL m) (fun z => sort2 (m + 1) z (pos i j.castSucc)) := by
      funext z; exact (sort2_embL_castSucc m z i j).symm
    rw [e]
    exact isWire_cmp _ (embL_atom m) (hW _)
  · have := isWire_cmp _ (embL_atom m) (hW (pos 1 (Fin.last m)))
    have e : precomp (embL m) (fun z => sort2 (m + 1) z (pos 1 (Fin.last m))) = LE m :=
      precomp_embL_maxLow m
    rwa [e] at this

/-- The two fixings that make up `embL`, as a family over the original inputs. -/
theorem image_embL_eq (m : ℕ) (S : Finset (BF (2 * (m + 1)))) :
    ((S.image (precomp (upd (pos 0 (Fin.last m)) false))).image
        (precomp (upd (pos 1 (Fin.last m)) true))).image (precomp (embL m)) =
      S.image (precomp (embL m)) := by
  simp only [Finset.image_image]
  apply Finset.image_congr
  intro f _
  funext z
  simp only [Function.comp, precomp, embL_eq, upd_low1, upd_low0]

/-- **Two classes die** when the low pair is fixed to `(0, 1)` (`m ≥ 1`), for a sorter family. -/
theorem kill_embL_two {m : ℕ} (hm : 1 ≤ m) {S : Finset (BF (2 * (m + 1)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (m + 1) z p)) :
    N (S.image (precomp (embL m))) + 2 ≤ N S := by
  have k1 := kill_one hS (pos 0 (Fin.last m)) false
    ⟨minLow m, minLow_mem hm hW, not_triv_minLow hm, not_indep_minLow m⟩
  have hS1 := sl_cmp _ (upd_atom (pos 0 (Fin.last m)) false) hS
  have k2 := kill_one hS1 (pos 1 (Fin.last m)) true
    ⟨precomp (upd (pos 0 (Fin.last m)) false) (maxLow m),
      Finset.mem_image_of_mem _ (maxLow_mem hm hW), ?_, not_indep_maxLow m⟩
  · have hle := N_cmp_le (embL m) (embL_atom m)
      (((S.image (precomp (upd (pos 0 (Fin.last m)) false))).image
        (precomp (upd (pos 1 (Fin.last m)) true))))
    rw [image_embL_eq] at hle
    omega
  · intro hT
    have := triv_cmp (embL m) (embL_atom m) hT
    have e : precomp (embL m) (precomp (upd (pos 0 (Fin.last m)) false) (maxLow m)) = LE m := by
      funext z
      simp only [precomp, maxLow, embL_eq, upd_low0]
      rw [← embL_eq]
      exact sort2_embL_max_low m z
    rw [e] at this
    exact not_triv_LE hm this

/-- **Combined families give the two-key bound.** -/
theorem sortFamBound_of_comb {m G : ℕ} (hm : 1 ≤ m) (h : CombBound m G) :
    SortFamBound 2 (m + 1) (G + 2) := by
  intro S F hF hS hW
  obtain rfl := hF.eq_sort2
  obtain ⟨h1, h2, h3⟩ := restrict_embL hS hW
  have := h _ h1 h2 h3
  have := kill_embL_two hm hS hW
  omega


/-! ### Combined families under the top pair -/

theorem LE_emb0 (w : ℕ) (z : Fin (2 * w) → Bool) : LE (w + 1) (emb0 w z) = LE w z := by
  unfold LE
  rw [val_key_emb0, val_key_emb0]

/-- **Combined families, top pair: `+4`.**  The restriction to the top pair `0, 0` of a family
containing the `(w+2)`-bit sorter and `LE (w+2)` contains the `(w+1)`-bit sorter and `LE (w+1)`,
and `step4` (which only uses the sorter outputs) kills four classes. -/
theorem comb_succ_top {w B : ℕ} (h : CombBound (w + 1) B) : CombBound (w + 2) (B + 4) := by
  intro S hS hW hL
  have h4 := step4 hS hW
  have ih := h (S.image (precomp (emb0 (w + 1)))) (sl_cmp _ (emb0_atom (w + 1)) hS) (by
      intro p
      obtain ⟨i, j, rfl⟩ := pos_surjective p
      have e : (fun z => sort2 (w + 1) z (pos i j)) =
          precomp (emb0 (w + 1)) (fun z => sort2 (w + 2) z (pos i j.succ)) := by
        funext z; exact (sort2_emb0 (w + 1) z i j).symm
      rw [e]
      exact isWire_cmp _ (emb0_atom (w + 1)) (hW _)) (by
      have := isWire_cmp _ (emb0_atom (w + 1)) hL
      have e : precomp (emb0 (w + 1)) (LE (w + 2)) = LE (w + 1) :=
        funext fun z => LE_emb0 (w + 1) z
      rwa [e] at this)
  omega

/-! ### Base case: one bit -/

theorem three_le_N {m : ℕ} {S : Finset (BF m)} {a b c : BF m} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (haT : ¬Triv a) (hbT : ¬Triv b) (hcT : ¬Triv c) (hab : norm a ≠ norm b)
    (hac : norm a ≠ norm c) (hbc : norm b ≠ norm c) : 3 ≤ N S := by
  have sub : ({norm a, norm b, norm c} : Finset (BF m)) ⊆
      (S.image norm).filter (fun f => ¬Triv f) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_image]
    rcases hk with rfl | rfl | rfl
    · exact ⟨⟨a, ha, rfl⟩, by rwa [triv_norm]⟩
    · exact ⟨⟨b, hb, rfl⟩, by rwa [triv_norm]⟩
    · exact ⟨⟨c, hc, rfl⟩, by rwa [triv_norm]⟩
  have := Finset.card_le_card sub
  rwa [Finset.card_eq_three.2 ⟨_, _, _, hab, hac, hbc, rfl⟩] at this

theorem LE_one (z : Fin (2 * 1) → Bool) :
    LE 1 z = (!(z (pos 0 0)) || z (pos 1 0)) := by
  unfold LE
  cases h0 : z (pos 0 0) <;> cases h1 : z (pos 1 0) <;> simp [val, key, h0, h1]

/-- **One bit**: a family with the two sorter outputs and `LE 1` has three classes. -/
theorem combBound_one : CombBound 1 3 := by
  intro S hS hW hL
  have hxy : (pos 0 0 : Fin (2 * (0 + 1))) ≠ pos 1 0 := fun h => by
    simpa using (pos_injective h).1
  have hm := hW (pos 0 0)
  rw [funext (sort2_top0 (w := 0))] at hm
  have hM := hW (pos 1 0)
  rw [funext (sort2_top1 (w := 0))] at hM
  have eL : LE 1 = fun z : Fin (2 * 1) → Bool => (!(z (pos 0 0)) || z (pos 1 0)) :=
    funext LE_one
  have hLT : ¬Triv (LE 1) := not_triv_LE le_rfl
  have hLm : LE 1 ∈ S := hL.resolve_left fun ha => hLT (atom_triv ha)
  have pt : ∀ u v : Bool, ∃ z : Fin (2 * 1) → Bool, z (pos 0 0) = u ∧ z (pos 1 0) = v :=
    fun u v => ⟨fun p => if p = pos 0 0 then u else v, by simp, by simp [hxy.symm]⟩
  refine three_le_N (hm.resolve_left fun h => and_not_triv' hxy (atom_triv h))
    (hM.resolve_left fun h => or_not_triv' hxy (atom_triv h)) hLm
    (and_not_triv' hxy) (or_not_triv' hxy) hLT (and_or_norm_ne hxy) ?_ ?_
  · intro h
    rcases norm_eq_cases h with h | h
    · obtain ⟨z, h0, h1⟩ := pt false false
      have := congrFun h z; rw [eL] at this; simp [h0, h1] at this
    · obtain ⟨z, h0, h1⟩ := pt true true
      have := congrFun h z; rw [eL] at this; simp [h0, h1] at this
  · intro h
    rcases norm_eq_cases h with h | h
    · obtain ⟨z, h0, h1⟩ := pt true false
      have := congrFun h z; rw [eL] at this; simp [h0, h1] at this
    · obtain ⟨z, h0, h1⟩ := pt true true
      have := congrFun h z; rw [eL] at this; simp [h0, h1] at this

/-- **Unconditional: combined families have slope 4** (`CombBound m (4 m - 1)`, `m ≥ 1`). -/
theorem combBound_four : ∀ n : ℕ, CombBound (n + 1) (3 + 4 * n)
  | 0 => by simpa using combBound_one
  | n + 1 => by
    have := comb_succ_top (combBound_four n)
    rwa [show 3 + 4 * n + 4 = 3 + 4 * (n + 1) by ring] at this

/-! ### The conditional statements -/

/-- **OPEN (combined top-tie lemma, `k` classes).**  A straight-line family over the `2 (w+1)`
inputs of the `(w+1)`-bit two-key sorter that contains the sorter outputs AND `LE (w+1)` loses at
least `k` classes when the top bit pair is fixed to `0, 0`.  `CombTopTie 4` is a theorem
(`step4`, `comb_succ_top`); `CombTopTie 6` is the new open statement.  Not proved. -/
def CombTopTie (k : ℕ) : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 1))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 1) z p)) → IsWire S (LE (w + 1)) →
    N (S.image (precomp (emb0 w))) + k ≤ N S

/-- **OPEN.**  The combined top-tie lemma with six classes. -/
def CombTopTie6 : Prop := CombTopTie 6

theorem combTopTie_four : CombTopTie 4 := by
  intro w hw S hS hW _
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  exact step4 hS hW

/-- Combined families under `CombTopTie k`: slope `k`, base `3`. -/
theorem combBound_of_topTie {k : ℕ} (H : CombTopTie k) :
    ∀ n : ℕ, CombBound (n + 1) (3 + k * n)
  | 0 => by simpa using combBound_one
  | n + 1 => by
    have ih := combBound_of_topTie H n
    intro S hS hW hL
    have hk := H (n + 1) (by omega) S hS hW hL
    have := ih (S.image (precomp (emb0 (n + 1)))) (sl_cmp _ (emb0_atom (n + 1)) hS) (by
      intro p
      obtain ⟨i, j, rfl⟩ := pos_surjective p
      have e : (fun z => sort2 (n + 1) z (pos i j)) =
          precomp (emb0 (n + 1)) (fun z => sort2 (n + 2) z (pos i j.succ)) := by
        funext z; exact (sort2_emb0 (n + 1) z i j).symm
      rw [e]
      exact isWire_cmp _ (emb0_atom (n + 1)) (hW _)) (by
      have := isWire_cmp _ (emb0_atom (n + 1)) hL
      have e : precomp (emb0 (n + 1)) (LE (n + 2)) = LE (n + 1) :=
        funext fun z => LE_emb0 (n + 1) z
      rwa [e] at this)
    have e2 : 3 + k * (n + 1) = 3 + k * n + k := by ring
    omega

/-- **Conditional** (`CombTopTie k`): the two-key family bound `3 + k n + 2` for `n + 2` bits. -/
theorem sortFamBound_of_topTie {k : ℕ} (H : CombTopTie k) (n : ℕ) :
    SortFamBound 2 (n + 2) (3 + k * n + 2) :=
  sortFamBound_of_comb (by omega) (combBound_of_topTie H n)

/-- **Conditional slope 6** (`CombTopTie6`): `SortFamBound 2 m (6 m - 7)` for `m ≥ 2`
(`6 m - 7 = 6 (m - 2) + 5`). -/
theorem sortFamBound_slope6_of_topTie6 (H : CombTopTie6) {m : ℕ} (hm : 2 ≤ m) :
    SortFamBound 2 m (6 * m - 7) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have := sortFamBound_of_topTie H n
  rwa [show 3 + 6 * n + 2 = 6 * (n + 2) - 7 by omega] at this

/-- The conditional chain beats the proved `4 m` from `m = 4` on. -/
theorem slope6_beats_four {m : ℕ} (hm : 4 ≤ m) : 4 * m < 6 * m - 7 := by omega

/-- The exact shortfall: the target of `strictSeparation_three_of_twoKey_six` is `6 m - 2`; the
chain gives `6 m - 7`, five short. -/
theorem slope6_shortfall {m : ℕ} (hm : 4 ≤ m) : 6 * m - 7 + 5 = 6 * m - 2 := by omega

end SortVsCheck

#print axioms SortVsCheck.restrict_embL
#print axioms SortVsCheck.kill_embL_two
#print axioms SortVsCheck.sortFamBound_of_comb
#print axioms SortVsCheck.comb_succ_top
#print axioms SortVsCheck.combBound_one
#print axioms SortVsCheck.combBound_four
#print axioms SortVsCheck.combTopTie_four
#print axioms SortVsCheck.combBound_of_topTie
#print axioms SortVsCheck.sortFamBound_slope6_of_topTie6
