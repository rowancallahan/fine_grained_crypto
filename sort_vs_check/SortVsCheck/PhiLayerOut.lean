module

public import SortVsCheck.Phi
public import SortVsCheck.ManyKey
public import SortVsCheck.Layered
public import Mathlib.Tactic.LinearCombination

/-!
# Layer restriction: the output set alone loses `n - 1` at every layer

Paper statement (`data/twokey/theory/klayer.md`).  Let `W = span (1, inputs, outputs)` and
`U = span (1, inputs, S)` for a family `S` containing the outputs, and let `π = Lψ` be the
restriction `Z(j,c)` that sets bit layer `j` of every key to `c`.  Then `ker (π|W) = ker (π|U) ∩ W`.

Here the *D-measure* of a family is `dm S = dim span (1, inputs, S) - (m + 1)` (every class,
outputs included; this is the measure of the paper, not `Phi`, whose span `usp` leaves the output
classes out).

Proved:

* (i) `dsp_mono`, `dDrop_mono`, `rankLoss_le_dDrop`, `rankLoss_mono`: rank drop under any
  substitution `ψ` is monotone in the family, and dominates the `Phi` rank loss of `PhiCore`.
  `dm_restrict`: `dm (S|ψ) + dDrop ψ S ≤ dm S`.
* (ii) `layer_drop_out`: for every `n`, `w`, layer `j` and constant `c`, the output set of any
  sorter loses at least `n - 1`, and so (`layer_drop`) does every family containing it.
  Explicit witnesses: the `n` vectors `x_{i,j} + c` and the `n - 1` vectors `o_{i,j} + c`
  (`i < n - 1`) lie in `ker (π|W)`, and are independent (tested on one-layer inputs).
* (iii) `dBound_layers`: `DBound n w B → DBound n (w + 1) (B + (n - 1))`, hence
  `DBound n w ((n - 1) * w)`.  This is only `(n - 1) w`, weaker than the proved `2 n w + n - 3`
  on `N`, and in fact weaker than the trivial count `N ≥ n w` of distinct output classes.
  Caveat: `Phi` itself loses `≥ n` per layer for free (the `n` dying output classes), so the
  content here concerns the D-measure only.
-/

@[expose] public section

namespace SortVsCheck

open scoped Classical

/-! ### The D-measure and monotonicity of the drop -/

/-- `span (1, inputs, S)`. -/
noncomputable def dsp {m : ℕ} (S : Finset (BF m)) : Submodule (ZMod 2) (PV m) :=
  Submodule.span (ZMod 2) (baseSet m ∪ zv '' (S : Set (BF m)))

/-- The D-measure: `dim span (1, inputs, S) - (m + 1)`. -/
noncomputable def dm {m : ℕ} (S : Finset (BF m)) : ℕ :=
  Module.finrank (ZMod 2) (dsp S) - (m + 1)

theorem baseSp_le_dsp {m : ℕ} (S : Finset (BF m)) : baseSp m ≤ dsp S :=
  Submodule.span_mono Set.subset_union_left

theorem zv_mem_dsp {m : ℕ} {S : Finset (BF m)} {f : BF m} (h : f ∈ S) : zv f ∈ dsp S :=
  Submodule.subset_span (Or.inr ⟨f, h, rfl⟩)

theorem zv_mem_dsp_wire {m : ℕ} {S : Finset (BF m)} {f : BF m} (h : IsWire S f) : zv f ∈ dsp S := by
  rcases h with h | h
  · exact baseSp_le_dsp S (zv_atom_mem h)
  · exact zv_mem_dsp h

theorem dsp_mono {m : ℕ} {S S' : Finset (BF m)} (h : ∀ f ∈ S, IsWire S' f) : dsp S ≤ dsp S' := by
  unfold dsp
  rw [Submodule.span_le]
  rintro v (hv | ⟨f, hf, rfl⟩)
  · exact baseSp_le_dsp S' (Submodule.subset_span hv)
  · exact zv_mem_dsp_wire (h f hf)

section Drop

variable {m m' : ℕ} (ψ : (Fin m' → Bool) → (Fin m → Bool))

/-- Rank drop of the D-measure of `S` under `ψ`: kernel of `g ↦ g ∘ ψ` on `span (1, inputs, S)`
beyond the `m - m'` killed input coordinates. -/
noncomputable def dDrop (S : Finset (BF m)) : ℕ := kerOn ψ (dsp S) - (m - m')

/-- **Monotonicity** (i): a subfamily (or a family all of whose members are wires of the larger
one) has no larger rank drop. -/
theorem dDrop_mono {S S' : Finset (BF m)} (h : ∀ f ∈ S, IsWire S' f) : dDrop ψ S ≤ dDrop ψ S' :=
  Nat.sub_le_sub_right (kerOn_mono ψ (dsp_mono h)) _

theorem usp_le_dsp {S O : Finset (BF m)} : usp S O ≤ dsp S := by
  unfold usp dsp
  rw [Submodule.span_le]
  rintro v (hv | ⟨f, hf, rfl⟩)
  · exact Submodule.subset_span (Or.inl hv)
  · have : f ∈ S.image norm := (Finset.mem_filter.1 hf).1
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 this
    have h1 : zv g ∈ dsp S := zv_mem_dsp hg
    have h2 : (1 : PV m) ∈ dsp S := baseSp_le_dsp S (one_mem_baseSp m)
    rcases zv_norm g with e | e
    · rw [e]; exact h1
    · rw [e]; exact Submodule.add_mem _ h2 h1

/-- The `Phi` rank loss of `PhiCore` is at most the D-rank drop of the family. -/
theorem rankLoss_le_dDrop (S O : Finset (BF m)) : rankLoss ψ S O ≤ dDrop ψ S :=
  Nat.sub_le_sub_right (kerOn_mono ψ usp_le_dsp) _

/-- `rankLoss` is monotone in the family (same output set). -/
theorem rankLoss_mono {S S' : Finset (BF m)} (O : Finset (BF m)) (h : S ⊆ S') :
    rankLoss ψ S O ≤ rankLoss ψ S' O := by
  unfold rankLoss
  refine Nat.sub_le_sub_right (kerOn_mono ψ ?_) _
  unfold usp
  refine Submodule.span_mono (Set.union_subset_union_right _ ?_)
  refine Set.image_mono ?_
  intro f hf
  simp only [nonOut, Finset.coe_filter, Finset.mem_image, Set.mem_ofPred_eq] at hf ⊢
  obtain ⟨⟨g, hg, rfl⟩, h2⟩ := hf
  exact ⟨⟨g, h hg, rfl⟩, h2⟩

/-- **Restriction inequality for the D-measure.** -/
theorem dm_restrict (hψ : ∀ p, Atom (fun z => ψ z p))
    (hsurj : ∀ q : Fin m', ∃ p : Fin m, ∀ z, ψ z p = z q) (S : Finset (BF m)) :
    dm (S.image (precomp ψ)) + dDrop ψ S ≤ dm S := by
  have hle : dsp (S.image (precomp ψ)) ≤ (dsp S).map (Lψ ψ) := by
    unfold dsp
    rw [Submodule.span_le]
    rintro v (hv | ⟨f, hf, rfl⟩)
    · have h1 : v ∈ baseSp m' := Submodule.subset_span hv
      rw [← map_baseSp ψ hψ hsurj] at h1
      exact Submodule.map_mono (baseSp_le_dsp S) h1
    · rw [Finset.mem_coe, Finset.mem_image] at hf
      obtain ⟨g, hg, rfl⟩ := hf
      exact ⟨zv g, zv_mem_dsp hg, Lψ_zv ψ g⟩
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_map_add_finrank_inf_ker (Lψ ψ) (dsp S)
  have hkb := kerOn_base ψ hψ hsurj
  have hkm := kerOn_mono ψ (baseSp_le_dsp S)
  have hb1 := finrank_baseSp m
  have hb2 := finrank_baseSp m'
  have hU1 : Module.finrank (ZMod 2) (baseSp m) ≤ Module.finrank (ZMod 2) (dsp S) :=
    Submodule.finrank_mono (baseSp_le_dsp S)
  have hU2 : Module.finrank (ZMod 2) (baseSp m') ≤
      Module.finrank (ZMod 2) (dsp (S.image (precomp ψ))) :=
    Submodule.finrank_mono (baseSp_le_dsp _)
  unfold dm dDrop
  unfold kerOn at hkb hkm ⊢
  omega

end Drop

/-! ### The layer restriction `Z(j, c)` -/

/-- Insert the constant `c` as bit `j` of every key. -/
def layerEmb (n w : ℕ) (j : Fin (w + 1)) (c : Bool) (z : Fin (n * w) → Bool) :
    Fin (n * (w + 1)) → Bool :=
  ofKeys fun i => Fin.insertNth j c (key z i)

@[simp] theorem layerEmb_same (n w : ℕ) (j : Fin (w + 1)) (c : Bool) (z : Fin (n * w) → Bool)
    (i : Fin n) : layerEmb n w j c z (pos i j) = c := by
  simp [layerEmb]

@[simp] theorem layerEmb_above (n w : ℕ) (j : Fin (w + 1)) (c : Bool) (z : Fin (n * w) → Bool)
    (i : Fin n) (l : Fin w) : layerEmb n w j c z (pos i (j.succAbove l)) = z (pos i l) := by
  simp [layerEmb, key]

theorem layerEmb_atom (n w : ℕ) (j : Fin (w + 1)) (c : Bool) (p : Fin (n * (w + 1))) :
    Atom (fun z => layerEmb n w j c z p) := by
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨l', rfl⟩
  · exact Or.inl ⟨c, by funext z; simp⟩
  · exact Or.inr ⟨pos i l', by funext z; simp⟩

theorem layerEmb_surj (n w : ℕ) (j : Fin (w + 1)) (c : Bool) (q : Fin (n * w)) :
    ∃ p : Fin (n * (w + 1)), ∀ z, layerEmb n w j c z p = z q := by
  obtain ⟨i, l, rfl⟩ := pos_surjective q
  exact ⟨pos i (j.succAbove l), fun z => layerEmb_above n w j c z i l⟩

/-- A sorter outputs, at layer `j`, the constant `c` when every key has bit `j` equal to `c`. -/
theorem IsSort.out_layer {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort F) (j : Fin (w + 1)) (c : Bool) (z : Fin (n * w) → Bool) (i : Fin n) :
    F (layerEmb n w j c z) (pos i j) = c := by
  obtain ⟨π, hπ⟩ := (hF (layerEmb n w j c z)).1
  have := congrFun (hπ i) j
  change F _ (pos i j) = layerEmb n w j c z (pos (π i) j) at this
  rw [this, layerEmb_same]

/-! ### Independence of the explicit witnesses -/

/-- `0/1` indicator in `ZMod 2`. -/
def ind (b : Bool) : ZMod 2 := if b then 1 else 0

theorem independence_core (n : ℕ) (a : Fin n → ZMod 2) (b : Fin (n - 1) → ZMod 2) (cz : ZMod 2)
    (h : ∀ y : Fin n → Bool,
      ∑ i, a i * (ind (y i) + cz) +
        ∑ k, b k * (ind (decide (n ≤ (k : ℕ) + weight y)) + cz) = 0) :
    a = 0 ∧ b = 0 := by
  have h0 := h (fun _ => false)
  have hk0 : ∀ k : Fin (n - 1), decide (n ≤ (k : ℕ) + weight (fun _ : Fin n => false)) = false := by
    intro k; have := k.isLt; simp [weight_zero]; omega
  simp only [hk0, ind, Bool.false_eq_true, ite_false, zero_add, ← Finset.sum_mul] at h0
  have h' : ∀ y : Fin n → Bool,
      ∑ i, a i * ind (y i) + ∑ k, b k * ind (decide (n ≤ (k : ℕ) + weight y)) = 0 := by
    intro y
    have := h y
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at this h0
    linear_combination this - h0
  -- singles
  have ha : a = 0 := by
    funext i
    have := h' (fun i' => decide (i' = i))
    have hw : weight (fun i' : Fin n => decide (i' = i)) = 1 := by
      unfold weight; simp [Finset.filter_eq']
    have hb : ∀ k : Fin (n - 1),
        decide (n ≤ (k : ℕ) + weight (fun i' : Fin n => decide (i' = i))) = false := by
      intro k; have := k.isLt; rw [hw]; simp; omega
    simp only [hb, ind, Bool.false_eq_true, ite_false, mul_zero, Finset.sum_const_zero,
      add_zero, decide_eq_true_eq, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    simpa using this
  subst ha
  refine ⟨rfl, ?_⟩
  have hs : ∀ t : ℕ, t ≤ n → ∑ k, b k * ind (decide (n ≤ (k : ℕ) + t)) = 0 := by
    intro t ht
    have := h' (fun i : Fin n => decide ((i : ℕ) < t))
    have hw : weight (fun i : Fin n => decide ((i : ℕ) < t)) = t := by
      unfold weight
      simp only [decide_eq_true_eq]
      rw [Fin.card_filter_val_lt]; omega
    simpa [hw] using this
  funext k0
  have hk := k0.isLt
  have e1 := hs (n - k0) (by omega)
  have e2 := hs (n - k0 - 1) (by omega)
  have : b k0 = ∑ k, b k * ind (decide (n ≤ (k : ℕ) + (n - k0))) +
      ∑ k, b k * ind (decide (n ≤ (k : ℕ) + (n - k0 - 1))) := by
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single k0]
    · rw [decide_eq_true (by omega), decide_eq_false (by omega)]
      simp [ind]
    · intro k _ hne
      have hne' : (k : ℕ) ≠ k0 := fun e => hne (Fin.ext e)
      rw [← mul_add]
      have : ind (decide (n ≤ (k : ℕ) + (n - k0))) + ind (decide (n ≤ (k : ℕ) + (n - k0 - 1))) = 0 := by
        have hk' := k.isLt
        by_cases h1 : (k : ℕ) < k0
        · rw [decide_eq_false (by omega), decide_eq_false (by omega)]; simp [ind]
        · rw [decide_eq_true (by omega), decide_eq_true (by omega)]
          simp only [ind, ite_true]; decide
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [this, e1, e2]; simp

/-! ### The output set loses `n - 1` at every layer -/

/-- The raw output functions of `F`. -/
noncomputable def outSet {k : ℕ} (F : (Fin k → Bool) → Fin k → Bool) : Finset (BF k) :=
  Finset.univ.image fun p => fun z => F z p

theorem zv_add_self {m : ℕ} (f : BF m) : zv f + zv f = 0 := by
  funext x
  exact CharTwo.add_self_eq_zero _

theorem zv_apply {m : ℕ} (f : BF m) (x : Fin m → Bool) : zv f x = ind (f x) := rfl

section Layer

variable {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}

/-- The `n + (n - 1)` explicit kernel witnesses: `x_{i,j} + c` and `o_{i,j} + c` (`i < n - 1`). -/
noncomputable def witness (F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool)
    (j : Fin (w + 1)) (c : Bool) : Fin n ⊕ Fin (n - 1) → PV (n * (w + 1))
  | Sum.inl i => zv (fun x => x (pos i j)) + zv (fun _ => c)
  | Sum.inr k => zv (fun x => F x (pos ⟨k, by omega⟩ j)) + zv (fun _ => c)

theorem witness_mem (hF : IsSort F) (j : Fin (w + 1)) (c : Bool) (s : Fin n ⊕ Fin (n - 1)) :
    witness F j c s ∈ dsp (outSet F) ⊓ LinearMap.ker (Lψ (layerEmb n w j c)) := by
  have hc : zv (fun _ : Fin (n * (w + 1)) → Bool => c) ∈ dsp (outSet F) :=
    baseSp_le_dsp _ (zv_const_mem c)
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · cases s with
    | inl i => exact Submodule.add_mem _ (baseSp_le_dsp _ (input_mem_baseSp _)) hc
    | inr k =>
      refine Submodule.add_mem _ (zv_mem_dsp ?_) hc
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
  · rw [LinearMap.mem_ker]
    cases s with
    | inl i =>
      simp only [witness, map_add, Lψ_zv]
      have : precomp (layerEmb n w j c) (fun x : Fin (n * (w + 1)) → Bool => x (pos i j)) =
          precomp (layerEmb n w j c) (fun _ => c) := by
        funext z; simp [precomp]
      rw [this]; exact zv_add_self _
    | inr k =>
      simp only [witness, map_add, Lψ_zv]
      have : precomp (layerEmb n w j c) (fun x => F x (pos ⟨k, by omega⟩ j)) =
          precomp (layerEmb n w j c) (fun _ => c) := by
        funext z; simp only [precomp]; rw [hF.out_layer j c z]
      rw [this]; exact zv_add_self _


theorem witness_independent (hF : IsSort F) (j : Fin (w + 1)) (c : Bool) :
    LinearIndependent (ZMod 2) (witness F j c) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hev : ∀ y : Fin n → Bool,
      ∑ i, g (Sum.inl i) * (ind (y i) + ind c) +
        ∑ k : Fin (n - 1), g (Sum.inr k) *
          (ind (decide (n ≤ (k : ℕ) + weight y)) + ind c) = 0 := by
    intro y
    have := congrFun hg (levelEmb n (w + 1) j y)
    simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type, Pi.add_apply,
      Pi.zero_apply, smul_eq_mul, witness, zv_apply] at this
    have h1 : ∀ i : Fin n, (levelEmb n (w + 1) j y) (pos i j) = y i := by
      intro i; simp [levelEmb, levelKey]
    have h2 : ∀ k : Fin (n - 1), F (levelEmb n (w + 1) j y) (pos ⟨k, by omega⟩ j) =
        decide (n ≤ (k : ℕ) + weight y) := by
      intro k; rw [hF.eval_level]; simp
    simpa [h1, h2] using this
  obtain ⟨ha, hb⟩ := independence_core n (fun i => g (Sum.inl i)) (fun k => g (Sum.inr k))
    (ind c) hev
  intro s
  cases s with
  | inl i => exact congrFun ha i
  | inr k => exact congrFun hb k

theorem kerOn_witness (hF : IsSort F) (j : Fin (w + 1)) (c : Bool) :
    2 * n - 1 ≤ kerOn (layerEmb n w j c) (dsp (outSet F)) := by
  have hli := witness_independent hF j c
  have hspan : Submodule.span (ZMod 2) (Set.range (witness F j c)) ≤
      dsp (outSet F) ⊓ LinearMap.ker (Lψ (layerEmb n w j c)) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact witness_mem hF j c s
  have h1 := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hli] at h1
  simp only [Fintype.card_sum, Fintype.card_fin] at h1
  unfold kerOn
  omega

/-- **(ii) The output set alone loses `n - 1` at every layer `j` and constant `c`.** -/
theorem layer_drop_out (hF : IsSort F) (j : Fin (w + 1)) (c : Bool) :
    n - 1 ≤ dDrop (layerEmb n w j c) (outSet F) := by
  have h := kerOn_witness hF j c
  unfold dDrop
  have : n * (w + 1) - n * w = n := by rw [Nat.mul_succ]; omega
  rw [this]; omega

/-- **(ii) For every family containing the outputs**: the D-drop at every layer is `≥ n - 1`. -/
theorem layer_drop (hF : IsSort F) {S : Finset (BF (n * (w + 1)))}
    (hW : ∀ p, IsWire S (fun z => F z p)) (j : Fin (w + 1)) (c : Bool) :
    n - 1 ≤ dDrop (layerEmb n w j c) S := by
  refine (layer_drop_out hF j c).trans (dDrop_mono _ ?_)
  intro f hf
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hf
  exact hW p

end Layer

/-! ### (iii) Iterating over the layers -/

/-- `dm ≥ B` for every straight-line family containing the outputs of an `n`-key sorter. -/
def DBound (n w B : ℕ) : Prop :=
  ∀ (S : Finset (BF (n * w))) (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool),
    IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) → B ≤ dm S

theorem layerEmb_zero (n w : ℕ) : layerEmb n w 0 false = emb0n n w := by
  funext z
  simp only [layerEmb, emb0n, Fin.insertNth_zero']

/-- **(iii) One more layer costs `n - 1` more** in the D-measure (top layer, `c = 0`). -/
theorem dBound_step {n w B : ℕ} (hB : DBound n w B) : DBound n (w + 1) (B + (n - 1)) := by
  intro S F hF hS hW
  have h2 := layer_drop hF hW 0 false
  rw [layerEmb_zero] at h2
  have h1 := dm_restrict (emb0n n w) (emb0n_atom n w)
    (fun q => by simpa [layerEmb_zero] using layerEmb_surj n w 0 false q) S
  have hW' : ∀ p, IsWire (S.image (precomp (emb0n n w))) (fun z => lowSort F z p) := by
    intro p
    obtain ⟨i, l, rfl⟩ := pos_surjective p
    rw [lowSort_pos]
    exact isWire_cmp _ (emb0n_atom n w) (hW _)
  have h3 := hB _ _ hF.lowSort (sl_cmp _ (emb0n_atom n w) hS) hW'
  omega

/-- **Over all layers**: `dm ≥ (n - 1) * w` for every straight-line family containing the outputs of
an `n`-key sorter of `w`-bit keys.  (Weaker than the trivial `N ≥ n w` count and than the proved
`2 n w + n - 3` bound on `N`.) -/
theorem dBound_layers (n : ℕ) : ∀ w : ℕ, DBound n w ((n - 1) * w)
  | 0 => fun S F _ _ _ => Nat.zero_le _
  | w + 1 => by
    have := dBound_step (dBound_layers n w)
    rwa [← Nat.mul_succ] at this

end SortVsCheck
