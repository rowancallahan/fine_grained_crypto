module

public import SortVsCheck.TwoKey

/-!
# Sorting `n` keys of `w` bits needs `2 * n * w + n - 4` gates

We count classes (up to complement) of non-trivial gate functions, as in `Threshold.lean` and
`TwoKey.lean`, and peel off the most significant bit of all `n` keys, one key at a time, always
fixing the top bit to `0`. While `m` top bits are still free (the others being `0`):

* `m ≥ 3`: the AND of the free top bits is an output; it dies when any free top bit is fixed to
  `0`. The first non-trivial gate `g` depending on a free top bit reads some free top bit `t`
  directly and collapses onto its other input when `t` is fixed; `g` is not the AND (it does not
  behave like it under `t := 1`). Two classes die (`step2`);
* `m = 2`: AND, OR and the first gate that is not symmetric in the two free top bits die, then
  one more class when the last top bit is fixed (`last_two`, as in `TwoKey.step4`). Four classes
  die;
* when all top bits are `0`, what is left computes a sorter of `n` keys of one bit less.

So a bit layer costs `2 * (n - 2) + 4 = 2 * n` classes, and the last layer (one-bit keys) costs
`3 * n - 4` by `sl_bound3`: in total `2 * n * (w - 1) + 3 * n - 4 = 2 * n * w + n - 4`.
For `n = 2` this is the `4 * w - 2` of `TwoKey.lean`.

Main results: `sl_many_key` (class count), `many_key_lower_bound_of_fanIn` (any fan-in-2 basis),
`many_key_lower_bound` (`B₂`).

Not done here: three classes per fixed top bit for `m ≥ 3` (which would give `3 * n - 2` per
layer). The `Threshold52` argument goes through, with the constant forced to `0`, when the first
gate depending on a free top bit is `G (x, x')` or of AND type `x ∧ v`; the obstruction is again a
masking gate `x ⊕ v` with `v` a non-trivial function of the lower bits, through which everything
factors.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-! ### Two classes die: the AND of at least three variables and the first gate reading one -/

/-- The AND of the variables in `T`. -/
def andT {m : ℕ} (T : Finset (Fin m)) : BF m := fun z => decide (∀ t ∈ T, z t = true)

theorem andT_true {m : ℕ} (T : Finset (Fin m)) : andT T (fun _ => true) = true := by
  simp [andT]

theorem andT_upd_false {m : ℕ} {T : Finset (Fin m)} {t : Fin m} (ht : t ∈ T)
    (z : Fin m → Bool) : andT T (upd t false z) = false := by
  simp only [andT, decide_eq_false_iff_not]
  intro h
  simpa using h t ht

theorem andT_not_triv {m : ℕ} {T : Finset (Fin m)} {s s' : Fin m} (hs : s ∈ T) (hs' : s' ∈ T)
    (hne : s ≠ s') : ¬Triv (andT T) := fun hT =>
  triv_dep_unique hT hne (z := fun _ => true) (z' := fun _ => true) (c := false) (c' := false)
    (by rw [andT_upd_false hs, andT_true]; simp) (by rw [andT_upd_false hs', andT_true]; simp)

theorem upd_comm {m : ℕ} {s t : Fin m} (h : s ≠ t) (c c' : Bool) (z : Fin m → Bool) :
    upd s c (upd t c' z) = upd t c' (upd s c z) := by
  unfold upd
  exact (Function.update_comm h c c' z).symm

theorem indepOf_precomp_upd {m : ℕ} {s t : Fin m} (h : s ≠ t) (c : Bool) {f : BF m}
    (hf : IndepOf s f) : IndepOf s (precomp (upd t c) f) := by
  intro z c'
  change f (upd t c (upd s c' z)) = f (upd t c z)
  rw [← upd_comm h, hf]

/-- **Two classes die** when a suitable variable of `T` is fixed to `0`: the AND of `T` and the
first non-trivial gate depending on a variable of `T`. -/
theorem step2 {m : ℕ} {S : Finset (BF m)} (hS : SL S) (T : Finset (Fin m)) (hT : 3 ≤ T.card)
    (hA : andT T ∈ S) : ∃ t ∈ T, N (S.image (precomp (upd t false))) + 2 ≤ N S := by
  set P : BF m → Prop := fun f => ∀ s ∈ T, IndepOf s f with hP
  have hop : ∀ (op : Bool → Bool → Bool) (u v : BF m), P u → P v →
      P (fun z => op (u z) (v z)) := fun op u v hu hv s hs => indepOf_op op u v (hu s hs) (hv s hs)
  obtain ⟨t0, ht0, t1, ht1, h01⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
  have hAT : ¬Triv (andT T) := andT_not_triv ht0 ht1 h01
  have hAP : ¬P (andT T) := fun h => by
    have := h t0 ht0 (fun _ => true) false
    rw [andT_upd_false ht0, andT_true] at this
    cases this
  obtain ⟨g, hg, hgT, hgP, t, ht, hgc⟩ :=
    first_bad hS P (fun _ _ _ _ _ => rfl) hop ⟨_, hA, hAT, hAP⟩
  have htT : t ∈ T := by
    by_contra h
    exact ht fun s hs z c => upd_ne (fun e : t = s => h (e ▸ hs)) c z
  -- `g` is not the AND: look at `t := 1`
  obtain ⟨s, hs, s', hs', hss⟩ := Finset.one_lt_card.1
    (by rw [Finset.card_erase_of_mem htT]; omega : 1 < (T.erase t).card)
  obtain ⟨hst, hsT⟩ := Finset.mem_erase.1 hs
  obtain ⟨hst', hsT'⟩ := Finset.mem_erase.1 hs'
  have a1 : precomp (upd t true) (andT T) (fun _ => true) = true := by
    simp [precomp, andT, upd, Function.update_apply]
  have a0 : ∀ r ∈ T, r ≠ t → ∀ z,
      precomp (upd t true) (andT T) (upd r false z) = false := by
    intro r hr hrt z
    change andT T (upd t true (upd r false z)) = false
    rw [← upd_comm hrt]
    exact andT_upd_false hr _
  have hA1T : ¬Triv (precomp (upd t true) (andT T)) := fun hT' =>
    triv_dep_unique hT' hss (z := fun _ => true) (z' := fun _ => true) (c := false)
      (c' := false) (by rw [a0 s hsT hst, a1]; simp) (by rw [a0 s' hsT' hst', a1]; simp)
  have hA1I : ¬IndepOf s (precomp (upd t true) (andT T)) := fun h => by
    have := h (fun _ => true) false
    rw [a0 s hsT hst, a1] at this
    cases this
  have hgA : norm (andT T) ≠ norm g := by
    intro e
    have e' := cmp_congr (upd t true) e
    rcases hgc true with hT' | ⟨h, -, -, hhP, heq⟩
    · exact hA1T ((triv_congr e').2 hT')
    · exact hA1I (closed_norm (fun op u v => indepOf_op op u v) (heq.trans e'.symm)
        (indepOf_precomp_upd hst true (hhP s hsT)))
  have tA : Triv (precomp (upd t false) (andT T)) :=
    Or.inl ⟨false, funext fun z => andT_upd_false htT z⟩
  refine ⟨t, htT, ?_⟩
  have key := drop_set (upd t false) (upd_atom t false) (S := S) {norm (andT T), norm g} ?_ ?_
  · rwa [Finset.card_pair hgA] at key
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨_, hA, hAT, rfl⟩
    · exact ⟨g, hg, hgT, rfl⟩
  · intro f hf hfK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfK
    rcases hfK with e | e
    · exact Or.inl ((triv_congr (cmp_congr _ e)).2 tA)
    · rcases hgc false with hT' | ⟨h, hh, hhT, hhP, heq⟩
      · exact Or.inl ((triv_congr (cmp_congr _ e)).2 hT')
      · refine Or.inr ⟨h, hh, hhT, ?_, heq.trans (cmp_congr _ e).symm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e1 => hAP (closed_norm hop e1 hhP), fun e2 => hgP (closed_norm hop e2 hhP)⟩

/-! ### Four classes die on the last two variables -/

theorem image_upd_comm {m : ℕ} (S : Finset (BF m)) {x y : Fin m} (hxy : x ≠ y) :
    (S.image (precomp (upd y false))).image (precomp (upd x false)) =
      (S.image (precomp (upd x false))).image (precomp (upd y false)) := by
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext f z
  change f (upd y false (upd x false z)) = f (upd x false (upd y false z))
  rw [upd_comm hxy.symm]

/-- **Four classes die** when two variables `x, y` are fixed to `0`, if the family contains
`x ∧ y`, `x ∨ y`, a non-trivial function that is not symmetric in `(x, y)`, and still depends on
the second variable after the first is fixed. -/
theorem last_two {m : ℕ} {S : Finset (BF m)} (hS : SL S) {x y : Fin m} (hxy : x ≠ y)
    (hm : (fun z : Fin m → Bool => z x && z y) ∈ S)
    (hM : (fun z : Fin m → Bool => z x || z y) ∈ S)
    (hex : ∃ o ∈ S, ¬Triv o ∧ ¬Sym2 x y o)
    (hx : ∃ f ∈ S.image (precomp (upd y false)), ¬Triv f ∧ ¬IndepOf x f)
    (hy : ∃ f ∈ S.image (precomp (upd x false)), ¬Triv f ∧ ¬IndepOf y f) :
    N ((S.image (precomp (upd x false))).image (precomp (upd y false))) + 4 ≤ N S := by
  obtain ⟨g, hg, hgT, hgP, t, ht, hgc⟩ := first_bad hS (Sym2 x y) (fun _ _ => rfl) sym2_op hex
  have ht' : t = x ∨ t = y := by
    by_contra h
    simp only [not_or] at h
    exact ht fun z => by
      change z (Equiv.swap x y t) = z t
      rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  have hA := stepA hxy ht' hm hM hg hgT hgP (hgc false)
  rcases ht' with rfl | rfl
  · have hB := stepB (sl_cmp _ (upd_atom t false) hS) y hy
    omega
  · have hB := stepB (sl_cmp _ (upd_atom t false) hS) x hx
    rw [image_upd_comm S hxy] at hB
    omega

/-! ### Sorting functions -/

/-- `F` maps every input to its sorted rearrangement. -/
def IsSort {n w : ℕ} (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool) : Prop :=
  ∀ z, Rearrangement z (F z) ∧ SortedKeys (F z)

theorem val_lt_top {w : ℕ} (b : Fin (w + 1) → Bool) : val b < 2 ^ w ↔ b 0 = false := by
  rw [val_cons]
  have := val_lt (fun j : Fin w => b j.succ)
  cases h : b 0
  · simp only [Bool.toNat_false, iff_true]; omega
  · simp only [Bool.toNat_true]
    constructor
    · intro h'; omega
    · intro h'; cases h'

theorem val_two_bits {w : ℕ} (b : Fin (w + 2) → Bool) :
    val b = (b 0).toNat * 2 ^ (w + 1) + (b 1).toNat * 2 ^ w +
      val (fun j : Fin w => b j.succ.succ) := by
  rw [val_cons, val_cons (fun j : Fin (w + 1) => b j.succ)]
  simp [Nat.add_assoc]

/-- The top bit of output key `i` is `0` iff `i` is less than the number of keys with top bit
`0`. -/
theorem IsSort.top {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort F) (z : Fin (n * (w + 1)) → Bool) (i : Fin n) :
    F z (pos i 0) = false ↔
      (i : ℕ) < (Finset.univ.filter fun t : Fin n => z (pos t 0) = false).card := by
  have h := rank_lemma (hF z).1 (hF z).2 (2 ^ w) i
  simp only [val_lt_top] at h
  exact h

/-! ### Fixing the top bits of the keys outside `R` to `0` -/

/-- Set the top bit of every key outside `R` to `0`. -/
def zero {n w : ℕ} (R : Finset (Fin n)) (z : Fin (n * (w + 1)) → Bool) :
    Fin (n * (w + 1)) → Bool :=
  ofKeys fun i j => if j = 0 ∧ i ∉ R then false else z (pos i j)

@[simp] theorem zero_pos {n w : ℕ} (R : Finset (Fin n)) (z : Fin (n * (w + 1)) → Bool)
    (i : Fin n) (j : Fin (w + 1)) :
    zero R z (pos i j) = if j = 0 ∧ i ∉ R then false else z (pos i j) := by
  simp [zero]

theorem zero_atom {n w : ℕ} (R : Finset (Fin n)) (p : Fin (n * (w + 1))) :
    Atom (fun z => zero R z p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  by_cases h : j = 0 ∧ i ∉ R
  · exact Or.inl ⟨false, by funext z; simp [h]⟩
  · exact Or.inr ⟨pos i j, by funext z; simp [h]⟩

theorem zero_univ {n w : ℕ} (z : Fin (n * (w + 1)) → Bool) : zero Finset.univ z = z := by
  funext p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  simp

theorem zero_upd {n w : ℕ} (R : Finset (Fin n)) (t : Fin n) (z : Fin (n * (w + 1)) → Bool) :
    zero R (upd (pos t 0) false z) = zero (R.erase t) z := by
  funext p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  simp only [zero_pos, upd, Function.update_apply, pos_eq_iff, Finset.mem_erase]
  by_cases hj : j = 0 <;> by_cases hi : i = t <;> by_cases hR : i ∈ R <;> simp [hj, hi, hR]

theorem image_zero_upd {n w : ℕ} (S : Finset (BF (n * (w + 1)))) (R : Finset (Fin n))
    (t : Fin n) :
    (S.image (precomp (zero R))).image (precomp (upd (pos t 0) false)) =
      S.image (precomp (zero (R.erase t))) := by
  rw [Finset.image_image]
  congr 1
  funext f z
  change f (zero R (upd (pos t 0) false z)) = f (zero (R.erase t) z)
  rw [zero_upd]

/-- Number of keys whose top bit is `0` after `zero R`. -/
theorem card_zero {n w : ℕ} (R : Finset (Fin n)) (z : Fin (n * (w + 1)) → Bool) :
    (Finset.univ.filter fun t : Fin n => zero R z (pos t 0) = false).card =
      n - R.card + (R.filter fun t => z (pos t 0) = false).card := by
  have e : (Finset.univ.filter fun t : Fin n => zero R z (pos t 0) = false) =
      Rᶜ ∪ R.filter fun t => z (pos t 0) = false := by
    ext t
    by_cases ht : t ∈ R <;> simp [ht]
  rw [e, Finset.card_union_of_disjoint, Finset.card_compl, Fintype.card_fin]
  rw [Finset.disjoint_left]
  intro t ht ht'
  exact (Finset.mem_compl.1 ht) (Finset.mem_filter.1 ht').1

/-- Under `zero R`, the top bit of output key `n - |R|` is the AND of the free top bits. -/
theorem IsSort.top_and {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort F) (R : Finset (Fin n)) (i : Fin n) (hi : (i : ℕ) = n - R.card)
    (z : Fin (n * (w + 1)) → Bool) :
    F (zero R z) (pos i 0) = decide (∀ t ∈ R, z (pos t 0) = true) := by
  have h := hF.top (zero R z) i
  rw [card_zero, hi] at h
  have h2 : F (zero R z) (pos i 0) = false ↔ ∃ t ∈ R, z (pos t 0) = false := by
    rw [h]
    constructor
    · intro h'
      have : 0 < (R.filter fun t => z (pos t 0) = false).card := by omega
      obtain ⟨t, ht⟩ := Finset.card_pos.1 this
      exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩
    · rintro ⟨t, ht, hz⟩
      have : 0 < (R.filter fun t => z (pos t 0) = false).card :=
        Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hz⟩⟩
      omega
  cases hv : F (zero R z) (pos i 0)
  · obtain ⟨t, ht, hz⟩ := h2.1 hv
    symm
    rw [decide_eq_false_iff_not]
    intro h'
    rw [h' t ht] at hz
    cases hz
  · symm
    rw [decide_eq_true_iff]
    intro t ht
    by_contra hz
    have := h2.2 ⟨t, ht, by simpa using hz⟩
    rw [hv] at this
    cases this

/-- Under `zero R`, the top bit of the last output key is the OR of the free top bits. -/
theorem IsSort.top_or {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort F) (R : Finset (Fin n)) (i : Fin n) (hi : (i : ℕ) + 1 = n)
    (z : Fin (n * (w + 1)) → Bool) :
    F (zero R z) (pos i 0) = decide (∃ t ∈ R, z (pos t 0) = true) := by
  have h := hF.top (zero R z) i
  rw [card_zero] at h
  have hR : R.card ≤ n := by simpa using Finset.card_le_univ R
  have hle := Finset.card_filter_le R fun t => z (pos t 0) = false
  have h2 : F (zero R z) (pos i 0) = false ↔ ∀ t ∈ R, z (pos t 0) = false := by
    rw [h]
    constructor
    · intro h'
      have hc : (R.filter fun t => z (pos t 0) = false).card = R.card := by omega
      intro t ht
      have := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ R) hc.ge
      have ht' : t ∈ R.filter (fun t => z (pos t 0) = false) := by rw [this]; exact ht
      exact (Finset.mem_filter.1 ht').2
    · intro h'
      rw [Finset.filter_true_of_mem h']
      omega
  cases hv : F (zero R z) (pos i 0)
  · symm
    rw [decide_eq_false_iff_not]
    rintro ⟨t, ht, hz⟩
    rw [h2.1 hv t ht] at hz
    cases hz
  · symm
    rw [decide_eq_true_iff]
    by_contra hne
    have := h2.2 fun t ht => by
      by_contra hz
      exact hne ⟨t, ht, by simpa using hz⟩
    rw [hv] at this
    cases this

/-! ### The second bit of the largest output key -/

/-- If exactly one key has top bit `1`, it is the last output key. -/
theorem IsSort.max_unique {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort F) {z : Fin (n * (w + 1)) → Bool} {c : Fin n} (hc : z (pos c 0) = true)
    (hz : ∀ t, t ≠ c → z (pos t 0) = false) (i : Fin n) (hi : (i : ℕ) + 1 = n) :
    key (F z) i = key z c := by
  have htop : F z (pos i 0) = true := by
    by_contra h
    have h' := (hF.top z i).1 (by simpa using h)
    have hsub : (Finset.univ.filter fun t : Fin n => z (pos t 0) = false) ⊆
        Finset.univ.erase c := by
      intro t ht
      refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩
      rw [e] at ht
      simp [hc] at ht
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨π, hπ⟩ := (hF z).1
  have e : z (pos (π i) 0) = true := by
    have := congrFun (hπ i) 0
    change F z (pos i 0) = z (pos (π i) 0) at this
    rw [← this, htop]
  have : π i = c := by
    by_contra hne
    rw [hz _ hne] at e
    cases e
  rw [hπ, this]

/-- If all top bits are `0` and some key has second bit `1`, so does the last output key. -/
theorem IsSort.max_zero {n w : ℕ} {F : (Fin (n * (w + 2)) → Bool) → Fin (n * (w + 2)) → Bool}
    (hF : IsSort F) {z : Fin (n * (w + 2)) → Bool} {c : Fin n} (hc : z (pos c 1) = true)
    (hz : ∀ t, z (pos t 0) = false) (i : Fin n) (hi : (i : ℕ) + 1 = n) :
    F z (pos i 1) = true := by
  obtain ⟨π, hπ⟩ := (hF z).1
  have h0 : key (F z) i 0 = false := by rw [hπ]; exact hz _
  have hle : val (key z c) ≤ val (key (F z) i) := by
    have e : key z c = key (F z) (π.symm c) := by rw [hπ, Equiv.apply_symm_apply]
    rw [e]
    refine (hF z).2 _ _ (Fin.le_def.2 ?_)
    have := (π.symm c).isLt
    omega
  have h1 := val_two_bits (key z c)
  have h2 := val_two_bits (key (F z) i)
  have e1 : key z c 1 = true := hc
  rw [e1] at h1
  rw [h0] at h2
  have hlt := val_lt (fun j : Fin w => key (F z) i j.succ.succ)
  by_contra hne
  have e2 : key (F z) i 1 = false := by
    have : F z (pos i 1) = false := by simpa using hne
    exact this
  rw [e2] at h2
  simp only [Bool.toNat_false, Bool.toNat_true] at h1 h2
  omega

set_option linter.unusedSimpArgs false in
/-- After fixing the top bits outside `R` to `0`, the second bit of the largest output key is
non-trivial and depends on every free top bit. -/
theorem IsSort.low_dep {n w : ℕ} {F : (Fin (n * (w + 2)) → Bool) → Fin (n * (w + 2)) → Bool}
    (hF : IsSort F) (hn : 2 ≤ n) (i : Fin n) (hi : (i : ℕ) + 1 = n) (R : Finset (Fin n))
    {b : Fin n} (hb : b ∈ R) :
    ¬Triv (precomp (zero R) (fun z => F z (pos i 1))) ∧
      ¬IndepOf (pos b 0) (precomp (zero R) (fun z => F z (pos i 1))) := by
  obtain ⟨c, hcb⟩ : ∃ c : Fin n, c ≠ b := by
    by_cases h : (b : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  -- top bit of `b` set, toggle its second bit
  have v1 : precomp (zero R) (fun z => F z (pos i 1))
      (upd (pos b 1) true fun p => decide (p = pos b 0)) = true := by
    change F _ (pos i 1) = true
    have := congrFun (hF.max_unique (c := b)
      (z := zero R (upd (pos b 1) true fun p => decide (p = pos b 0)))
      (by simp [upd, Function.update_apply, pos_eq_iff, hb])
      (fun t ht => by simp [upd, Function.update_apply, pos_eq_iff, ht]) i hi) 1
    change F _ (pos i 1) = _ at this
    rw [this]
    simp [key, upd, Function.update_apply, pos_eq_iff]
  have v2 : precomp (zero R) (fun z => F z (pos i 1)) (fun p => decide (p = pos b 0)) = false := by
    change F _ (pos i 1) = false
    have := congrFun (hF.max_unique (c := b) (z := zero R (fun p => decide (p = pos b 0)))
      (by simp [pos_eq_iff, hb]) (fun t ht => by simp [pos_eq_iff, ht]) i hi) 1
    change F _ (pos i 1) = _ at this
    rw [this]
    simp [key, pos_eq_iff]
  -- second bit of `c` set, toggle the top bit of `b`
  have v3 : precomp (zero R) (fun z => F z (pos i 1))
      (upd (pos b 0) true fun p => decide (p = pos c 1)) = false := by
    change F _ (pos i 1) = false
    have := congrFun (hF.max_unique (c := b)
      (z := zero R (upd (pos b 0) true fun p => decide (p = pos c 1)))
      (by simp [upd, Function.update_apply, pos_eq_iff, hb])
      (fun t ht => by simp [upd, Function.update_apply, pos_eq_iff, ht]) i hi) 1
    change F _ (pos i 1) = _ at this
    rw [this]
    simp [key, upd, Function.update_apply, pos_eq_iff, hcb.symm]
  have v4 : precomp (zero R) (fun z => F z (pos i 1)) (fun p => decide (p = pos c 1)) = true := by
    change F _ (pos i 1) = true
    exact hF.max_zero (c := c) (by simp [pos_eq_iff]) (fun t => by simp [pos_eq_iff]) i hi
  constructor
  · intro hT
    exact triv_dep_unique hT (i := pos b 1) (j := pos b 0) (by simp [pos_eq_iff])
      (z := fun p => decide (p = pos b 0)) (c := true)
      (z' := fun p => decide (p = pos c 1)) (c' := true)
      (by rw [v1, v2]; simp) (by rw [v3, v4]; simp)
  · intro hI
    have := hI (fun p => decide (p = pos c 1)) true
    rw [v3, v4] at this
    cases this

set_option linter.unusedSimpArgs false in
/-- With two free top bits, the second bit of the largest output key is not symmetric in
them. -/
theorem IsSort.low_nonsym {n w : ℕ} {F : (Fin (n * (w + 2)) → Bool) → Fin (n * (w + 2)) → Bool}
    (hF : IsSort F) (i : Fin n) (hi : (i : ℕ) + 1 = n) (R : Finset (Fin n))
    {a b : Fin n} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) :
    ¬Sym2 (pos a 0) (pos b 0) (precomp (zero R) (fun z => F z (pos i 1))) := by
  intro h
  have h1 := h (fun p => decide (p = pos a 0) || decide (p = pos a 1))
  change F _ (pos i 1) = F _ (pos i 1) at h1
  have e1 := congrFun (hF.max_unique (c := a)
    (z := zero R (fun p => decide (p = pos a 0) || decide (p = pos a 1)))
    (by simp [pos_eq_iff, ha]) (fun t ht => by simp [pos_eq_iff, ht]) i hi) 1
  have e2 := congrFun (hF.max_unique (c := b)
    (z := zero R (fun p => (fun p => decide (p = pos a 0) || decide (p = pos a 1))
      (Equiv.swap (pos a 0) (pos b 0) p)))
    (by simp [pos_eq_iff, hb])
    (fun t ht => by
      by_cases hta : t = a
      · subst hta; simp [pos_eq_iff, hab, hab.symm]
      · simp [pos_eq_iff, Equiv.swap_apply_def, ht, hta]) i hi) 1
  change F _ (pos i 1) = _ at e1 e2
  rw [e1, e2] at h1
  simp [key, pos_eq_iff, Equiv.swap_apply_def, hab, hab.symm] at h1

/-! ### Peeling the top bit of all keys -/

/-- Prepend a `0` bit to every key. -/
def emb0n (n w : ℕ) (z : Fin (n * w) → Bool) : Fin (n * (w + 1)) → Bool :=
  ofKeys fun i => Fin.cons (α := fun _ => Bool) false (key z i)

@[simp] theorem emb0n_zero (n w : ℕ) (z : Fin (n * w) → Bool) (i : Fin n) :
    emb0n n w z (pos i 0) = false := by
  simp [emb0n]

@[simp] theorem emb0n_succ (n w : ℕ) (z : Fin (n * w) → Bool) (i : Fin n) (j : Fin w) :
    emb0n n w z (pos i j.succ) = z (pos i j) := by
  simp [emb0n, key]

theorem emb0n_atom (n w : ℕ) (p : Fin (n * (w + 1))) : Atom (fun z => emb0n n w z p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  cases j using Fin.cases with
  | zero => exact Or.inl ⟨false, by funext z; simp⟩
  | succ j => exact Or.inr ⟨pos i j, by funext z; simp⟩

theorem val_key_emb0n (n w : ℕ) (z : Fin (n * w) → Bool) (i : Fin n) :
    val (key (emb0n n w z) i) = val (key z i) := by
  rw [val_cons]
  simp [key]
  rfl

theorem zero_emb0n (n w : ℕ) (R : Finset (Fin n)) (z : Fin (n * w) → Bool) :
    zero R (emb0n n w z) = emb0n n w z := by
  funext p
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  rw [zero_pos]
  split_ifs with h
  · rw [h.1, emb0n_zero]
  · rfl

/-- The sorter of the low bits obtained from a sorter by fixing all top bits to `0`. -/
def lowSort {n w : ℕ} (F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool)
    (z : Fin (n * w) → Bool) : Fin (n * w) → Bool :=
  ofKeys fun i j => F (emb0n n w z) (pos i j.succ)

theorem lowSort_pos {n w : ℕ} (F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool)
    (i : Fin n) (j : Fin w) :
    (fun z => lowSort F z (pos i j)) = precomp (emb0n n w) (fun z => F z (pos i j.succ)) := by
  funext z
  simp [lowSort, precomp]

theorem IsSort.lowSort {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort F) : IsSort (lowSort F) := by
  intro z
  obtain ⟨π, hπ⟩ := (hF (emb0n n w z)).1
  have hk : ∀ i, key (SortVsCheck.lowSort F z) i = key z (π i) := by
    intro i
    funext j
    have := congrFun (hπ i) j.succ
    change F (emb0n n w z) (pos i j.succ) = emb0n n w z (pos (π i) j.succ) at this
    rw [emb0n_succ] at this
    simpa [SortVsCheck.lowSort, key] using this
  refine ⟨⟨π, hk⟩, fun i j hij => ?_⟩
  have := (hF (emb0n n w z)).2 i j hij
  rw [hπ, hπ, val_key_emb0n, val_key_emb0n] at this
  rw [hk, hk]
  exact this

/-- **Peeling the top bit of all `n` keys kills `2 * n` classes.** -/
theorem layer {n w : ℕ} (hn : 2 ≤ n)
    {F : (Fin (n * (w + 2)) → Bool) → Fin (n * (w + 2)) → Bool} (hF : IsSort F)
    {S : Finset (BF (n * (w + 2)))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) :
    N (S.image (precomp (emb0n n (w + 1)))) + 2 * n ≤ N S := by
  have hinj : Function.Injective (fun t : Fin n => (pos t 0 : Fin (n * (w + 2)))) :=
    fun t t' h => (pos_injective h).1
  let lst : Fin n := ⟨n - 1, by omega⟩
  have hlst : (lst : ℕ) + 1 = n := by simp only [lst]; omega
  have hSR : ∀ R : Finset (Fin n), SL (S.image (precomp (zero R))) := fun R =>
    sl_cmp _ (zero_atom R) hS
  have hWR : ∀ (R : Finset (Fin n)) p,
      IsWire (S.image (precomp (zero R))) (precomp (zero R) (fun z => F z p)) := fun R p =>
    isWire_cmp _ (zero_atom R) (hW p)
  have claim : ∀ (k : ℕ) (R : Finset (Fin n)), R.card = k + 2 →
      N (S.image (precomp (zero (∅ : Finset (Fin n))))) + 2 * (k + 2) ≤
        N (S.image (precomp (zero R))) := by
    intro k
    induction k with
    | zero =>
      intro R hR
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hR
      have hxy : (pos a 0 : Fin (n * (w + 2))) ≠ pos b 0 := fun h => hab (pos_injective h).1
      have ha : a ∈ ({a, b} : Finset (Fin n)) := by simp
      have hb : b ∈ ({a, b} : Finset (Fin n)) := by simp
      have hm : (fun z : Fin (n * (w + 2)) → Bool => z (pos a 0) && z (pos b 0)) ∈
          S.image (precomp (zero {a, b})) := by
        have := hWR {a, b} (pos ⟨n - 2, by omega⟩ 0)
        have e : precomp (zero {a, b}) (fun z => F z (pos ⟨n - 2, by omega⟩ 0)) =
            fun z : Fin (n * (w + 2)) → Bool => z (pos a 0) && z (pos b 0) := by
          funext z
          change F (zero {a, b} z) _ = _
          rw [hF.top_and {a, b} _ (by rw [Finset.card_pair hab])]
          simp
        rw [e] at this
        exact this.resolve_left fun h => and_not_triv' hxy (atom_triv h)
      have hM : (fun z : Fin (n * (w + 2)) → Bool => z (pos a 0) || z (pos b 0)) ∈
          S.image (precomp (zero {a, b})) := by
        have := hWR {a, b} (pos lst 0)
        have e : precomp (zero {a, b}) (fun z => F z (pos lst 0)) =
            fun z : Fin (n * (w + 2)) → Bool => z (pos a 0) || z (pos b 0) := by
          funext z
          change F (zero {a, b} z) _ = _
          rw [hF.top_or {a, b} _ hlst]
          simp
        rw [e] at this
        exact this.resolve_left fun h => or_not_triv' hxy (atom_triv h)
      have hoT := fun (R : Finset (Fin n)) (c : Fin n) (hc : c ∈ R) =>
        hF.low_dep hn lst hlst R hc
      have hoS : ∀ (R : Finset (Fin n)) (c : Fin n), c ∈ R →
          precomp (zero R) (fun z => F z (pos lst 1)) ∈ S.image (precomp (zero R)) :=
        fun R c hc => (hWR R (pos lst 1)).resolve_left fun h => (hoT R c hc).1 (atom_triv h)
      have key := last_two (hSR {a, b}) hxy hm hM
        ⟨_, hoS _ a ha, (hoT _ a ha).1, hF.low_nonsym lst hlst _ ha hb hab⟩
        (by
          rw [image_zero_upd]
          have : a ∈ ({a, b} : Finset (Fin n)).erase b := Finset.mem_erase.2 ⟨hab, ha⟩
          exact ⟨_, hoS _ a this, hoT _ a this⟩)
        (by
          rw [image_zero_upd]
          have : b ∈ ({a, b} : Finset (Fin n)).erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
          exact ⟨_, hoS _ b this, hoT _ b this⟩)
      rw [image_zero_upd, image_zero_upd] at key
      have e : (({a, b} : Finset (Fin n)).erase a).erase b = ∅ := by
        ext t; simp; tauto
      rw [e] at key
      omega
    | succ k ih =>
      intro R hR
      set T : Finset (Fin (n * (w + 2))) := R.image fun t => pos t 0 with hTdef
      have hTc : T.card = R.card := Finset.card_image_of_injective _ hinj
      have hA : andT T ∈ S.image (precomp (zero R)) := by
        have hRn : R.card ≤ n := by simpa using Finset.card_le_univ R
        have := hWR R (pos ⟨n - R.card, by omega⟩ 0)
        have e : precomp (zero R) (fun z => F z (pos ⟨n - R.card, by omega⟩ 0)) = andT T := by
          funext z
          change F (zero R z) _ = _
          rw [hF.top_and R _ rfl]
          simp [andT, hTdef]
        rw [e] at this
        obtain ⟨s, hs, s', hs', hss⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
        exact this.resolve_left fun h => andT_not_triv hs hs' hss (atom_triv h)
      obtain ⟨t, ht, hstep⟩ := step2 (hSR R) T (by omega) hA
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
      rw [image_zero_upd] at hstep
      have := ih (R.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
      omega
  have h1 := claim (n - 2) Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have e1 : S.image (precomp (zero (Finset.univ : Finset (Fin n)))) = S := by
    have : precomp (zero (Finset.univ : Finset (Fin n))) = (id : BF (n * (w + 2)) → _) := by
      funext f z
      change f (zero Finset.univ z) = f z
      rw [zero_univ]
    rw [this, Finset.image_id]
  rw [e1] at h1
  have e2 : S.image (precomp (emb0n n (w + 1))) =
      (S.image (precomp (zero (∅ : Finset (Fin n))))).image (precomp (emb0n n (w + 1))) := by
    rw [Finset.image_image]
    congr 1
    funext f z
    change f (emb0n n (w + 1) z) = f (zero ∅ (emb0n n (w + 1) z))
    rw [zero_emb0n]
  have h2 := N_cmp_le (emb0n n (w + 1)) (emb0n_atom n (w + 1))
    (S.image (precomp (zero (∅ : Finset (Fin n)))))
  rw [e2]
  omega

/-! ### One-bit keys -/

/-- The output of a sorting function on an input with one-bit keys embedded. -/
theorem IsSort.eval_emb {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (h : IsSort F) (y : Fin n → Bool) (i : Fin n) (j : Fin (w + 1)) :
    F (emb n w y) (pos i j) = (decide (j = Fin.last w) && decide (n ≤ i + weight y)) := by
  have hr := rank_lemma (h (emb n w y)).1 (h (emb n w y)).2 1 i
  obtain ⟨π, hπ⟩ := (h (emb n w y)).1
  have hk : key (F (emb n w y)) i = lowKey w (y (π i)) := by
    rw [hπ]; simp [emb]
  have hc := card_false_eq y
  have hv : ∀ b : Bool, b.toNat < 1 ↔ b = false := by intro b; cases b <;> simp
  rw [hk] at hr
  simp only [emb, key_ofKeys, val_lowKey, hv] at hr
  have he : F (emb n w y) (pos i j) = lowKey w (y (π i)) j := congrFun hk j
  rw [he]
  unfold lowKey
  by_cases hj : j = Fin.last w
  · simp only [hj, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro ht
      have : ¬ ((i : ℕ) < (Finset.univ.filter fun t : Fin n => y t = false).card) :=
        fun hlt => by have := hr.2 hlt; simp [ht] at this
      omega
    · intro hle
      by_contra ht
      have := hr.1 (by simpa using ht)
      omega
  · simp [hj]

/-- One-bit keys: `3 * n - 4` classes. -/
theorem sl_one_bit {n : ℕ} {F : (Fin (n * (0 + 1)) → Bool) → Fin (n * (0 + 1)) → Bool}
    (hF : IsSort F) {S : Finset (BF (n * (0 + 1)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) : 3 * n - 4 ≤ N S := by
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
  have h1 := sl_bound3 n _ (sl_cmp _ (emb_atom n 0) hS) hthr
  exact h1.trans (N_cmp_le _ (emb_atom n 0) S)

/-! ### The bound -/

/-- A straight-line family containing the outputs of a sorter of `n ≥ 2` keys of `w ≥ 1` bits
has at least `2 * n * w + n - 4` non-trivial classes. -/
theorem sl_many_key {n : ℕ} (hn : 2 ≤ n) : ∀ (w : ℕ) (S : Finset (BF (n * w)))
    (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool), 1 ≤ w → IsSort F → SL S →
    (∀ p, IsWire S (fun z => F z p)) → 2 * n * w + n - 4 ≤ N S
  | 0, _, _, hw, _, _, _ => by omega
  | 1, S, F, _, hF, hS, hW => by
    have := sl_one_bit (n := n) (F := F) hF (S := S) hS hW
    omega
  | w + 2, S, F, _, hF, hS, hW => by
    have hl := layer hn hF hS hW
    have ih := sl_many_key hn (w + 1) (S.image (precomp (emb0n n (w + 1)))) (lowSort F)
      (by omega) hF.lowSort (sl_cmp _ (emb0n_atom n (w + 1)) hS) (by
        intro p
        obtain ⟨i, j, rfl⟩ := pos_surjective p
        rw [lowSort_pos]
        exact isWire_cmp _ (emb0n_atom n (w + 1)) (hW _))
    have e : 2 * n * (w + 2) = 2 * n * (w + 1) + 2 * n := Nat.mul_succ (2 * n) (w + 1)
    omega

universe v

/-- **Sorting `n ≥ 2` keys of `w ≥ 1` bits needs `2 * n * w + n - 4` gates** over any fan-in-2
basis. -/
theorem many_key_lower_bound_of_fanIn {σ : Signature.{v}} (I : Interpretation σ Bool) (n w : ℕ)
    (hn : 2 ≤ n) (hw : 1 ≤ w) (C : Circuit σ (n * w) (n * w)) (hC : C.FanInAtMost 2)
    (h : Sorts I C) : 2 * n * w + n - 4 ≤ C.size := by
  have hb := sl_many_key hn w (gateSet C.program I) (C.eval I) hw h
    (sl_gateSet C.program I hC) (fun p => isWire_wireFunction _ _ _)
  have hc : (gateSet C.program I).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction I j))
  exact hb.trans ((N_le_card _).trans hc)

/-- **Sorting `n ≥ 2` keys of `w ≥ 1` bits needs `2 * n * w + n - 4` gates** in `B₂`. -/
theorem many_key_lower_bound (n w : ℕ) (hn : 2 ≤ n) (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (h : Sorts B2 C) :
    2 * n * w + n - 4 ≤ C.size :=
  many_key_lower_bound_of_fanIn B2 n w hn hw C (fanInAtMost_two_full C.program) h

/-- Layer form of the bound: `2 * n` per bit layer above the last, `3 * n - 4` for the last. -/
theorem many_key_lower_bound' (n w : ℕ) (hn : 2 ≤ n) (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (h : Sorts B2 C) :
    2 * n * (w - 1) + (3 * n - 4) ≤ C.size := by
  have := many_key_lower_bound n w hn hw C h
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have e : 2 * n * (w + 1) = 2 * n * w + 2 * n := Nat.mul_succ (2 * n) w
  simp only [Nat.add_sub_cancel]
  omega

/-- For two keys the bound is the `4 * w - 2` of `two_key_lower_bound`. -/
theorem many_key_two (w : ℕ) (hw : 1 ≤ w) (C : Circuit (fullSignature 2 Bool) (2 * w) (2 * w))
    (h : Sorts B2 C) : 4 * w - 2 ≤ C.size := by
  have := many_key_lower_bound 2 w le_rfl hw C h
  omega

end SortVsCheck
