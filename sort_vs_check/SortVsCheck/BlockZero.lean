module

public import SortVsCheck.ManyKey
public import SortVsCheck.OneBitBetter

/-!
# Block zeroing: what zeroing a block of variables costs

Setting: straight-line families `S` (`SL S`), `N S` = number of non-trivial classes up to
complement. Let the variables split into a block `T` and the rest, and let `zeroOn T` be the
substitution `T := 0`.

**The block-zeroing conjecture is false.** It said: if `S` contains, as wires, the `n = |T|`
thresholds of the block `T`, then `N (S ∘ zeroOn T) + (3 * n - 3) ≤ N S` (`n ≥ 3`).

* It fails for `n = 4`: there is a straight-line family over `4 + 7` variables with `229` classes
  that contains the four thresholds of the block and has `221` classes after `T := 0`. Loss `8`,
  not `9`. For `n = 5` (`5 + 9` variables, `405` classes) the loss is `10`, not `12`.
* It fails for sorters too: there is a straight-line family over `12` variables containing all
  `12` outputs of the sorter of `4` keys of `3` bits, with `1142` classes, of which `1134` remain
  after the four top bits are set to `0`. Loss `8 = 2 * n`. So `ManyKey.layer` (`2 * n` per bit
  layer) is exact for `n = 4`, and no argument that only counts the classes lost when the top
  bits are zeroed can give `3 * n - 3` per layer.
* These families were found and checked by computer (`data/blockzero/`: generator `mask.py`,
  `sorter.py`; independent checkers `check.py`, `check_sorter.py`; the families as JSON).
  **They are not formalised in Lean**; nothing in this file depends on them.
* How they are built ("masking"): every wire carrying a value `v` that depends on the block is
  replaced by `v ⊕ m`, with `m` an XOR of two or three variables outside the block that is never
  computed on its own. An AND of two masked values is expanded into products of masked wires and
  mask variables, summed in an order in which no partial sum is trivial at `T := 0`. A threshold
  `t` is finally produced as `(t ∨ p) ∧ (t ∨ q)` with `p ∧ q = 0`, `p, q` functions of the other
  variables. Under `T := 0` only the `n` gates `x_i ⊕ y` and the `n` thresholds are lost.
* The general statement (any functions `f_1 … f_m` of the block, loss at least their joint
  complexity) is in addition refuted asymptotically by Uhlig's mass-production theorem (two
  copies of a hardest function cost `(1 + o(1))` times one copy). This is quoted from memory, not
  checked here.

**What is proved here.**

* `thr_block_loss`: the correct general bound. If `S` contains the `n` thresholds of the block
  `T` (`n = |T|`), then `N (S ∘ zeroOn T) + (2 * n - 2) ≤ N S`. By the examples above the truth
  for `n = 4, 5` is between `2 * n - 2` and `2 * n`.
* `sl_many_key_better`, `sorter_bound`: a sorter of `n ≥ 3` keys of `w ≥ 1` bits has at least
  `2 * n * w + n - 3` gates. This is `ManyKey.many_key_lower_bound` plus one (the last layer uses
  `sl_bound_better`, `3 * n - 3`, instead of `3 * n - 4`). It is the only unconditional
  improvement in this file.
* `LayerLoss n c` and `sl_of_layerLoss`, `sorter_bound_of_layerLoss`: if zeroing the top bits of
  a sorter always loses `c` classes then `c * (w - 1) + (3 * n - 3) ≤ size`.
  `layerLoss_two_mul` is the case `c = 2 * n` (proved, from `ManyKey.layer`). By the sorter
  example, `LayerLoss 4 9` is false, so this route cannot give `(3 * n - 3) * w`.

Not proved, not refuted: the variant with the better of `T := 0` and `T := 1` (the families
above lose `31` to `54` classes under `T := 1`).
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

namespace BlockZero

/-! ### Zeroing a block of variables -/

/-- Set every variable in `T` to `0`. -/
def zeroOn {m : ℕ} (T : Finset (Fin m)) (z : Fin m → Bool) : Fin m → Bool :=
  fun p => if p ∈ T then false else z p

theorem zeroOn_atom {m : ℕ} (T : Finset (Fin m)) (p : Fin m) : Atom (fun z => zeroOn T z p) := by
  by_cases h : p ∈ T
  · exact Or.inl ⟨false, by funext z; simp [zeroOn, h]⟩
  · exact Or.inr ⟨p, by funext z; simp [zeroOn, h]⟩

/-- The `k`-th threshold of the variables in `T`. -/
def thrOn {m : ℕ} (T : Finset (Fin m)) (k : ℕ) : BF m :=
  fun z => decide (k ≤ (T.filter fun t => z t = true).card)

theorem upd_zeroOn_erase {m : ℕ} {T : Finset (Fin m)} {t : Fin m} (ht : t ∈ T)
    (z : Fin m → Bool) : upd t false (zeroOn (T.erase t) z) = zeroOn T z := by
  funext p
  by_cases hp : p = t
  · subst hp; simp [zeroOn, ht]
  · rw [upd_ne hp]; simp [zeroOn, Finset.mem_erase, hp]

theorem thrOn_upd {m : ℕ} (T : Finset (Fin m)) (t : Fin m) (k : ℕ) :
    precomp (upd t false) (thrOn T k) = thrOn (T.erase t) k := by
  funext z
  have e : (T.filter fun s => upd t false z s = true) =
      ((T.erase t).filter fun s => upd t false z s = true) := by
    ext s
    by_cases hs : s = t
    · subst hs; simp
    · simp [Finset.mem_erase, hs]
  have e2 : ((T.erase t).filter fun s => upd t false z s = true) =
      ((T.erase t).filter fun s => z s = true) := by
    refine Finset.filter_congr fun s hs => ?_
    rw [upd_ne (Finset.ne_of_mem_erase hs)]
  simp only [precomp, thrOn, e, e2]

theorem thrOn_card {m : ℕ} (T : Finset (Fin m)) : thrOn T T.card = andT T := by
  funext z
  simp only [thrOn, andT]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro h t ht
    have := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun t => z t = true) T) h
    have ht' : t ∈ T.filter (fun t => z t = true) := by rw [this]; exact ht
    exact (Finset.mem_filter.1 ht').2
  · intro h
    rw [Finset.filter_true_of_mem h]

theorem thrOn_zeroOn {m : ℕ} (T : Finset (Fin m)) {k : ℕ} (hk : 1 ≤ k) :
    precomp (zeroOn T) (thrOn T k) = fun _ => false := by
  funext z
  have e : (T.filter fun t => zeroOn T z t = true) = ∅ := by
    apply Finset.filter_false_of_mem
    intro t ht
    simp [zeroOn, ht]
  simp only [precomp, thrOn, e, Finset.card_empty]
  simp; omega

theorem thrOn_pair_one {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    thrOn {a, b} 1 = fun z : Fin m → Bool => z a || z b := by
  funext z
  simp only [thrOn]
  rw [Finset.filter_insert, Finset.filter_singleton]
  cases ha : z a <;> cases hb : z b <;> simp [hab]

theorem thrOn_pair_two {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    thrOn {a, b} 2 = fun z : Fin m → Bool => z a && z b := by
  funext z
  simp only [thrOn]
  rw [Finset.filter_insert, Finset.filter_singleton]
  cases ha : z a <;> cases hb : z b <;> simp [hab]

/-- **Zeroing a block costs `2 * n - 2` classes** if the family contains the `n` thresholds of
the block. By the examples in the header the constant `2` cannot be replaced by `3`. -/
theorem thr_block_loss {m : ℕ} : ∀ (k : ℕ) (T : Finset (Fin m)) (S : Finset (BF m)),
    T.card = k → SL S → (∀ j, 1 ≤ j → j ≤ T.card → IsWire S (thrOn T j)) →
    N (S.image (precomp (zeroOn T))) + (2 * k - 2) ≤ N S
  | 0, T, S, _, _, _ => by simpa using N_cmp_le (zeroOn T) (zeroOn_atom T) S
  | 1, T, S, _, _, _ => by simpa using N_cmp_le (zeroOn T) (zeroOn_atom T) S
  | 2, T, S, hT, hS, hW => by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hT
    have hc : ({a, b} : Finset (Fin m)).card = 2 := hT
    have hor : (fun z : Fin m → Bool => z a || z b) ∈ S := by
      have := hW 1 le_rfl (by omega)
      rw [thrOn_pair_one hab] at this
      exact this.resolve_left fun h => or_not_triv' hab (atom_triv h)
    have hand : (fun z : Fin m → Bool => z a && z b) ∈ S := by
      have := hW 2 (by omega) (by omega)
      rw [thrOn_pair_two hab] at this
      exact this.resolve_left fun h => and_not_triv' hab (atom_triv h)
    have t1 : Triv (precomp (zeroOn {a, b}) (fun z : Fin m → Bool => z a || z b)) := by
      rw [← thrOn_pair_one hab, thrOn_zeroOn _ le_rfl]; exact Or.inl ⟨false, rfl⟩
    have t2 : Triv (precomp (zeroOn {a, b}) (fun z : Fin m → Bool => z a && z b)) := by
      rw [← thrOn_pair_two hab, thrOn_zeroOn _ (by omega)]; exact Or.inl ⟨false, rfl⟩
    have key := drop_set (zeroOn {a, b}) (zeroOn_atom _) (S := S)
      {norm (fun z : Fin m → Bool => z a && z b), norm (fun z : Fin m → Bool => z a || z b)}
      ?_ ?_
    · rwa [Finset.card_pair (and_or_norm_ne hab)] at key
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact ⟨_, hand, and_not_triv' hab, rfl⟩
      · exact ⟨_, hor, or_not_triv' hab, rfl⟩
    · intro f _ hfK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfK
      rcases hfK with e | e
      · exact Or.inl ((triv_congr (cmp_congr _ e)).2 t2)
      · exact Or.inl ((triv_congr (cmp_congr _ e)).2 t1)
  | k + 3, T, S, hT, hS, hW => by
    obtain ⟨s, hs, s', hs', hss⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
    have hA : andT T ∈ S := by
      have := hW T.card (by omega) le_rfl
      rw [thrOn_card] at this
      exact this.resolve_left fun h => andT_not_triv hs hs' hss (atom_triv h)
    obtain ⟨t, ht, hstep⟩ := step2 hS T (by omega) hA
    have hc : (T.erase t).card = k + 2 := by rw [Finset.card_erase_of_mem ht]; omega
    have ih := thr_block_loss (k + 2) (T.erase t) (S.image (precomp (upd t false))) hc
      (sl_cmp _ (upd_atom t false) hS) (by
        intro j hj1 hj2
        rw [← thrOn_upd]
        exact isWire_cmp _ (upd_atom t false) (hW j hj1 (by omega)))
    have e : (S.image (precomp (upd t false))).image (precomp (zeroOn (T.erase t))) =
        S.image (precomp (zeroOn T)) := by
      rw [Finset.image_image]
      congr 1
      funext f z
      change f (upd t false (zeroOn (T.erase t) z)) = f (zeroOn T z)
      rw [upd_zeroOn_erase ht]
    rw [e] at ih
    omega

/-! ### Sorters: one more gate -/

/-- One-bit keys, `n ≥ 3`: `3 * n - 3` classes. -/
theorem sl_one_bit_better {n : ℕ} (hn : 3 ≤ n)
    {F : (Fin (n * (0 + 1)) → Bool) → Fin (n * (0 + 1)) → Bool}
    (hF : IsSort F) {S : Finset (BF (n * (0 + 1)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) : 3 * n - 3 ≤ N S := by
  have hthr : ∀ k, 1 ≤ k → k ≤ n → IsWire (S.image (precomp (emb n 0))) (thr n k) := by
    intro k hk1 hkn
    have e : thr n k = precomp (emb n 0) (fun z => F z (pos ⟨n - k, by omega⟩ (Fin.last 0))) := by
      funext y
      change _ = F (emb n 0 y) (pos ⟨n - k, by omega⟩ (Fin.last 0))
      rw [hF.eval_emb y ⟨n - k, by omega⟩ (Fin.last 0)]
      simp only [thr, decide_true, Bool.true_and]
      have := weight_le y
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      omega
    rw [e]
    exact isWire_cmp _ (emb_atom n 0) (hW _)
  have h1 := sl_bound_better n hn _ (sl_cmp _ (emb_atom n 0) hS) hthr
  exact h1.trans (N_cmp_le _ (emb_atom n 0) S)

/-- `LayerLoss n c`: zeroing the top bit of all keys of a sorter of `n` keys (of at least two
bits) loses at least `c` classes, for every straight-line family containing the outputs. -/
def LayerLoss (n c : ℕ) : Prop :=
  ∀ (w : ℕ) (F : (Fin (n * (w + 2)) → Bool) → Fin (n * (w + 2)) → Bool)
    (S : Finset (BF (n * (w + 2)))), IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    N (S.image (precomp (emb0n n (w + 1)))) + c ≤ N S

/-- `ManyKey.layer`: the loss per layer is at least `2 * n`. (For `n = 4` it can be exactly
`2 * n`, see the header.) -/
theorem layerLoss_two_mul {n : ℕ} (hn : 2 ≤ n) : LayerLoss n (2 * n) :=
  fun _ _ _ hF hS hW => layer hn hF hS hW

/-- A loss of `c` classes per layer gives `c * (w - 1) + (3 * n - 3)` classes. -/
theorem sl_of_layerLoss {n c : ℕ} (hn : 3 ≤ n) (hL : LayerLoss n c) :
    ∀ (w : ℕ) (S : Finset (BF (n * w))) (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool),
    1 ≤ w → IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    c * (w - 1) + (3 * n - 3) ≤ N S
  | 0, _, _, hw, _, _, _ => by omega
  | 1, S, F, _, hF, hS, hW => by
    have := sl_one_bit_better hn (F := F) hF (S := S) hS hW
    simpa using this
  | w + 2, S, F, _, hF, hS, hW => by
    have hl := hL w F S hF hS hW
    have ih := sl_of_layerLoss hn hL (w + 1) (S.image (precomp (emb0n n (w + 1)))) (lowSort F)
      (by omega) hF.lowSort (sl_cmp _ (emb0n_atom n (w + 1)) hS) (by
        intro p
        obtain ⟨i, j, rfl⟩ := pos_surjective p
        rw [lowSort_pos]
        exact isWire_cmp _ (emb0n_atom n (w + 1)) (hW _))
    have e : c * (w + 2 - 1) = c * (w + 1 - 1) + c := by
      simp only [Nat.add_sub_cancel]
      exact Nat.mul_succ c w
    omega

/-- A straight-line family containing the outputs of a sorter of `n ≥ 3` keys of `w ≥ 1` bits has
at least `2 * n * w + n - 3` non-trivial classes. -/
theorem sl_many_key_better {n : ℕ} (hn : 3 ≤ n) (w : ℕ) (S : Finset (BF (n * w)))
    (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool) (hw : 1 ≤ w) (hF : IsSort F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) : 2 * n * w + n - 3 ≤ N S := by
  have h := sl_of_layerLoss hn (layerLoss_two_mul (by omega)) w S F hw hF hS hW
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have e : 2 * n * (w + 1) = 2 * n * w + 2 * n := Nat.mul_succ (2 * n) w
  simp only [Nat.add_sub_cancel] at h
  omega

universe v

/-- A loss of `c` classes per layer gives `c * (w - 1) + (3 * n - 3)` gates, over any fan-in-2
basis. -/
theorem sorter_bound_of_layerLoss_of_fanIn {σ : Signature.{v}} (I : Interpretation σ Bool)
    {n c : ℕ} (hn : 3 ≤ n) (hL : LayerLoss n c) (w : ℕ) (hw : 1 ≤ w)
    (C : Circuit σ (n * w) (n * w)) (hC : C.FanInAtMost 2) (h : Sorts I C) :
    c * (w - 1) + (3 * n - 3) ≤ C.size := by
  have hb := sl_of_layerLoss hn hL w (gateSet C.program I) (C.eval I) hw h
    (sl_gateSet C.program I hC) (fun p => isWire_wireFunction _ _ _)
  have hc : (gateSet C.program I).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction I j))
  exact hb.trans ((N_le_card _).trans hc)

/-- `B₂` version: a loss of `c` classes per layer gives `c * (w - 1) + (3 * n - 3)` gates. -/
theorem sorter_bound_of_layerLoss {n c : ℕ} (hn : 3 ≤ n) (hL : LayerLoss n c) (w : ℕ)
    (hw : 1 ≤ w) (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (h : Sorts B2 C) :
    c * (w - 1) + (3 * n - 3) ≤ C.size :=
  sorter_bound_of_layerLoss_of_fanIn B2 hn hL w hw C (fanInAtMost_two_full C.program) h

/-- **Sorting `n ≥ 3` keys of `w ≥ 1` bits needs `2 * n * w + n - 3` gates** over any fan-in-2
basis. -/
theorem sorter_bound_of_fanIn {σ : Signature.{v}} (I : Interpretation σ Bool) (n w : ℕ)
    (hn : 3 ≤ n) (hw : 1 ≤ w) (C : Circuit σ (n * w) (n * w)) (hC : C.FanInAtMost 2)
    (h : Sorts I C) : 2 * n * w + n - 3 ≤ C.size := by
  have hb := sl_many_key_better hn w (gateSet C.program I) (C.eval I) hw h
    (sl_gateSet C.program I hC) (fun p => isWire_wireFunction _ _ _)
  have hc : (gateSet C.program I).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction I j))
  exact hb.trans ((N_le_card _).trans hc)

/-- **Sorting `n ≥ 3` keys of `w ≥ 1` bits needs `2 * n * w + n - 3` gates** in `B₂`. One more
than `many_key_lower_bound`. -/
theorem sorter_bound : ∀ n w : ℕ, 3 ≤ n → 1 ≤ w →
    ∀ C : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 C →
      2 * n * w + n - 3 ≤ C.size :=
  fun n w hn hw C h => sorter_bound_of_fanIn B2 n w hn hw C (fanInAtMost_two_full C.program) h

end BlockZero

end SortVsCheck

