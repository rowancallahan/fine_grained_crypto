module

public import SortVsCheck.MultiBit

/-!
# Sorting two `w`-bit keys needs `4 * w - 2` gates

A sorter of two keys outputs `(min, max)`. We count classes (up to complement) of non-trivial
gate functions, as in `Threshold.lean`, and peel off the most significant bit pair
`x = a₀`, `y = b₀`:

* the two top outputs `x ∧ y` and `x ∨ y` are symmetric in `(x, y)`, and become trivial as soon
  as *one* of `x, y` is fixed;
* the low outputs are not symmetric in `(x, y)` (they are `a_j` under `(0, 1)` and `b_j` under
  `(1, 0)`), so there is a first non-trivial gate `g` that is not symmetric. One of its inputs is
  `± x` or `± y`; fixing that variable `t` collapses `g` onto its other input, a symmetric class
  or a trivial function. So fixing `t := 0` kills three classes: AND, OR and `g`;
* after that the low outputs still depend on the other variable `t'`, so fixing `t' := 0` kills
  at least one more class (the first gate depending on `t'`);
* what is left computes the sorter of the remaining `w - 1` bits.

Hence `N (w + 1) ≥ N w + 4` for `w ≥ 1`, and `N 1 ≥ 2`.

Main results: `sl_two_key` (class count), `two_key_lower_bound_of_fanIn` (any fan-in-2 basis),
`two_key_lower_bound` (`B₂`). Reusable tools: `drop_set` (a set `K` of classes that each become
trivial or merge with a class outside `K` costs `|K|`), `first_bad` (first non-trivial gate
outside a gate-closed property reads a variable whose projection is outside the property).

Not done here: a fifth class per bit pair. The obstruction is a "masking" gate `x ⊕ ρ(rest)`:
it can serve as the first non-symmetric gate and makes every partition-type property trivial
afterwards, so the remaining kills would have to be found as merges, not as collapsing gates.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-! ### Substitutions and dropping a set of classes -/

/-- Compose a function with a substitution of its inputs. -/
def precomp {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (f : BF m) : BF n := fun y => f (e y)

theorem norm_cmp_norm {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (f : BF m) :
    norm (precomp e (norm f)) = norm (precomp e f) := by
  rcases norm_cases f with h | h <;> rw [h]
  exact norm_not (precomp e f)

theorem cmp_congr {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) {f g : BF m}
    (h : norm f = norm g) : norm (precomp e f) = norm (precomp e g) := by
  rw [← norm_cmp_norm, h, norm_cmp_norm]

theorem triv_cmp {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {f : BF m} (h : Triv f) : Triv (precomp e f) := by
  rcases h with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · rcases he i with ⟨b', hb'⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨xor b b', by funext y; exact congrArg (xor b) (congrFun hb' y)⟩
    · exact Or.inr ⟨j, b, by funext y; exact congrArg (xor b) (congrFun hj y)⟩

theorem sl_cmp {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S : Finset (BF m)} (h : SL S) : SL (S.image (precomp e)) :=
  sl_comp e he h

theorem isWire_cmp {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S : Finset (BF m)} {u : BF m} (h : IsWire S u) :
    IsWire (S.image (precomp e)) (precomp e u) :=
  isWire_comp e he h

/-- **Dropping a set of classes.** If every class in `K` becomes trivial under the substitution
`e`, or merges with a class outside `K`, then the substitution loses at least `|K|` classes. -/
theorem drop_set {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S : Finset (BF m)} (K : Finset (BF m))
    (hK : ∀ k ∈ K, ∃ f ∈ S, ¬Triv f ∧ norm f = k)
    (hdead : ∀ f ∈ S, norm f ∈ K → Triv (precomp e f) ∨
      ∃ h ∈ S, ¬Triv h ∧ norm h ∉ K ∧ norm (precomp e h) = norm (precomp e f)) :
    N (S.image (precomp e)) + K.card ≤ N S := by
  set A := (S.image norm).filter (fun f => ¬Triv f) with hA
  have memA : ∀ f ∈ S, ¬Triv f → norm f ∈ A := fun f hf hT => by
    simp only [hA, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨f, hf, rfl⟩, by rwa [triv_norm]⟩
  have hKA : K ⊆ A := by
    intro k hk
    obtain ⟨f, hf, hT, rfl⟩ := hK k hk
    exact memA f hf hT
  have sub : ((S.image (precomp e)).image norm).filter (fun f => ¬Triv f) ⊆
      (A \ K).image (fun a => norm (precomp e a)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_image] at hz
    obtain ⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, hzT⟩ := hz
    have hfT : ¬Triv f := fun h => hzT (triv_norm.2 (triv_cmp e he h))
    by_cases hfK : norm f ∈ K
    · rcases hdead f hf hfK with hT | ⟨h, hh, hhT, hhK, heq⟩
      · exact absurd (triv_norm.2 hT) hzT
      · exact Finset.mem_image.2 ⟨norm h, Finset.mem_sdiff.2 ⟨memA h hh hhT, hhK⟩, by
          rw [norm_cmp_norm, heq]⟩
    · exact Finset.mem_image.2 ⟨norm f, Finset.mem_sdiff.2 ⟨memA f hf hfT, hfK⟩,
        norm_cmp_norm e f⟩
  have hle := (Finset.card_le_card sub).trans Finset.card_image_le
  have hc := Finset.card_sdiff_add_card_eq_card hKA
  change (((S.image (precomp e)).image norm).filter (fun f => ¬Triv f)).card + K.card ≤ A.card
  omega

/-- A substitution never creates classes. -/
theorem N_cmp_le {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) (S : Finset (BF m)) : N (S.image (precomp e)) ≤ N S := by
  have := drop_set e he (S := S) ∅ (by simp) (by simp)
  simpa using this

theorem two_le_N {m : ℕ} {S : Finset (BF m)} {a b : BF m} (ha : a ∈ S) (hb : b ∈ S)
    (haT : ¬Triv a) (hbT : ¬Triv b) (hab : norm a ≠ norm b) : 2 ≤ N S := by
  have sub : ({norm a, norm b} : Finset (BF m)) ⊆ (S.image norm).filter (fun f => ¬Triv f) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_image]
    rcases hk with rfl | rfl
    · exact ⟨⟨a, ha, rfl⟩, by rwa [triv_norm]⟩
    · exact ⟨⟨b, hb, rfl⟩, by rwa [triv_norm]⟩
  have := Finset.card_le_card sub
  rwa [Finset.card_pair hab] at this

/-! ### Fixing one variable -/

/-- Fix the variable `t` to `c` (the result is a function of the same variables that ignores
`t`). -/
def upd {m : ℕ} (t : Fin m) (c : Bool) (z : Fin m → Bool) : Fin m → Bool := Function.update z t c

@[simp] theorem upd_same {m : ℕ} (t : Fin m) (c : Bool) (z : Fin m → Bool) : upd t c z t = c := by
  simp [upd]

theorem upd_ne {m : ℕ} {t p : Fin m} (h : p ≠ t) (c : Bool) (z : Fin m → Bool) :
    upd t c z p = z p := by
  simp [upd, Function.update_of_ne h]

theorem upd_atom {m : ℕ} (t : Fin m) (c : Bool) (p : Fin m) : Atom (fun z => upd t c z p) := by
  by_cases h : p = t
  · subst h; exact Or.inl ⟨c, by funext z; simp⟩
  · exact Or.inr ⟨p, by funext z; exact upd_ne h c z⟩

/-- A property closed under gates is invariant under complement. -/
theorem closed_norm {m : ℕ} {P : BF m → Prop}
    (hop : ∀ (op : Bool → Bool → Bool) (u v : BF m), P u → P v → P (fun z => op (u z) (v z)))
    {f g : BF m} (h : norm f = norm g) (hf : P f) : P g := by
  rcases norm_eq_cases h.symm with rfl | rfl
  · exact hf
  · exact hop (fun a _ => !a) f f hf hf

/-- **First bad gate.** Let `P` be a property of functions closed under gates and containing the
constants. In a straight-line family containing a non-trivial function without `P`, there is a
non-trivial `g` without `P` and a variable `t` whose projection fails `P`, such that fixing `t`
makes `g` trivial or merges it with a non-trivial class having `P`. -/
theorem first_bad {m : ℕ} {S : Finset (BF m)} (hS : SL S) (P : BF m → Prop)
    (hconst : ∀ b, P (fun _ => b))
    (hop : ∀ (op : Bool → Bool → Bool) (u v : BF m), P u → P v → P (fun z => op (u z) (v z)))
    (hex : ∃ f ∈ S, ¬Triv f ∧ ¬P f) :
    ∃ g ∈ S, ¬Triv g ∧ ¬P g ∧ ∃ t : Fin m, ¬P (fun z => z t) ∧
      ∀ c, Triv (precomp (upd t c) g) ∨
        ∃ h ∈ S, ¬Triv h ∧ P h ∧ norm (precomp (upd t c) h) = norm (precomp (upd t c) g) := by
  obtain ⟨S0, op, u, v, hsub, hu, hv, hall, hm, hgT, hgP⟩ :=
    sl_first hS (fun f => ¬Triv f ∧ ¬P f) hex
  -- a wire without `P` is `± z t`
  have bad : ∀ w, IsWire S0 w → ¬P w →
      ∃ (t : Fin m) (b : Bool), ¬P (fun z => z t) ∧ w = fun z => xor b (z t) := by
    intro w hw hP
    have hT : Triv w := by
      rcases hw with hw | hw
      · exact atom_triv hw
      · by_contra hT; exact hall w hw ⟨hT, hP⟩
    rcases hT with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
    · exact absurd (hconst b) hP
    · exact ⟨i, b, fun h => hP (hop (fun a _ => xor b a) _ _ h h), rfl⟩
  -- collapsing
  have key : ∀ (op : Bool → Bool → Bool) (t : Fin m) (b : Bool) (v : BF m), IsWire S0 v →
      ∀ c, Triv (precomp (upd t c) (fun z => op (xor b (z t)) (v z))) ∨
        ∃ h ∈ S, ¬Triv h ∧ P h ∧
          norm (precomp (upd t c) h) = norm (precomp (upd t c) (fun z => op (xor b (z t)) (v z))) := by
    intro op t b v hv c
    have e : precomp (upd t c) (fun z => op (xor b (z t)) (v z)) =
        fun z => op (xor b c) (precomp (upd t c) v z) := by
      funext z; simp [precomp]
    rw [e]
    by_cases hvT : Triv v
    · exact Or.inl (triv_comp _ (triv_cmp _ (upd_atom t c) hvT))
    · have hvS : v ∈ S0 := hv.resolve_left fun ha => hvT (atom_triv ha)
      have hvP : P v := by
        by_contra hP; exact hall v hvS ⟨hvT, hP⟩
      rcases comp_bool (op (xor b c)) (precomp (upd t c) v) with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨v, hsub hvS, hvT, hvP, h.symm⟩
  by_cases hPu : P u
  · have hPv : ¬P v := fun hPv => hgP (hop op u v hPu hPv)
    obtain ⟨t, b, ht, rfl⟩ := bad v hv hPv
    exact ⟨_, hm, hgT, hgP, t, ht, key (fun a b => op b a) t b u hu⟩
  · obtain ⟨t, b, ht, rfl⟩ := bad u hu hPu
    exact ⟨_, hm, hgT, hgP, t, ht, key op t b v hv⟩

/-- A trivial function depends on at most one variable. -/
theorem triv_dep_unique {m : ℕ} {f : BF m} (hT : Triv f) {i j : Fin m} (hij : i ≠ j)
    {z z' : Fin m → Bool} {c c' : Bool} (h1 : f (upd i c z) ≠ f z)
    (h2 : f (upd j c' z') ≠ f z') : False := by
  rcases hT with ⟨b, rfl⟩ | ⟨k, b, rfl⟩
  · exact h1 rfl
  · by_cases hk : k = i
    · subst hk
      exact h2 (by simp only [upd_ne hij])
    · exact h1 (by simp only [upd_ne hk])

/-! ### Symmetry in two variables, independence of a variable -/

/-- `f` is symmetric in the variables `x, y`. -/
def Sym2 {m : ℕ} (x y : Fin m) (f : BF m) : Prop :=
  ∀ z : Fin m → Bool, f (fun p => z (Equiv.swap x y p)) = f z

/-- `f` does not depend on the variable `t`. -/
def IndepOf {m : ℕ} (t : Fin m) (f : BF m) : Prop := ∀ z c, f (upd t c z) = f z

theorem sym2_op {m : ℕ} {x y : Fin m} (op : Bool → Bool → Bool) (u v : BF m)
    (hu : Sym2 x y u) (hv : Sym2 x y v) : Sym2 x y (fun z => op (u z) (v z)) := by
  intro z
  change op (u _) (v _) = _
  rw [hu z, hv z]

theorem indepOf_op {m : ℕ} {t : Fin m} (op : Bool → Bool → Bool) (u v : BF m)
    (hu : IndepOf t u) (hv : IndepOf t v) : IndepOf t (fun z => op (u z) (v z)) := by
  intro z c
  change op (u _) (v _) = _
  rw [hu z c, hv z c]

theorem and_not_triv' {m : ℕ} {x y : Fin m} (hxy : x ≠ y) :
    ¬Triv (fun z : Fin m → Bool => z x && z y) := fun hT =>
  triv_dep_unique hT hxy (z := fun _ => true) (z' := fun _ => true) (c := false) (c' := false)
    (by simp) (by simp)

theorem or_not_triv' {m : ℕ} {x y : Fin m} (hxy : x ≠ y) :
    ¬Triv (fun z : Fin m → Bool => z x || z y) := fun hT =>
  triv_dep_unique hT hxy (z := fun _ => false) (z' := fun _ => false) (c := true) (c' := true)
    (by simp) (by simp)

theorem and_or_norm_ne {m : ℕ} {x y : Fin m} (hxy : x ≠ y) :
    norm (fun z : Fin m → Bool => z x && z y) ≠ norm (fun z : Fin m → Bool => z x || z y) := by
  intro h
  rcases norm_eq_cases h with h | h
  · have := congrFun h (fun p => decide (p = x))
    simp [hxy.symm] at this
  · have := congrFun h (fun _ => false)
    simp at this

theorem and_upd_triv {m : ℕ} {x y t : Fin m} (hxy : x ≠ y) (ht : t = x ∨ t = y) :
    Triv (precomp (upd t false) (fun z : Fin m → Bool => z x && z y)) := by
  refine Or.inl ⟨false, ?_⟩
  funext z
  rcases ht with rfl | rfl <;> simp [precomp]

theorem or_upd_triv {m : ℕ} {x y t : Fin m} (hxy : x ≠ y) (ht : t = x ∨ t = y) :
    Triv (precomp (upd t false) (fun z : Fin m → Bool => z x || z y)) := by
  rcases ht with rfl | rfl
  · exact Or.inr ⟨y, false, by funext z; simp [precomp, upd_ne hxy.symm]⟩
  · exact Or.inr ⟨x, false, by funext z; simp [precomp, upd_ne hxy]⟩

/-- **Three classes die** when one of `x, y` is fixed: AND, OR, and the first non-symmetric
gate. -/
theorem stepA {m : ℕ} {S : Finset (BF m)} {x y t : Fin m} (hxy : x ≠ y) (ht : t = x ∨ t = y)
    (hm : (fun z : Fin m → Bool => z x && z y) ∈ S)
    (hM : (fun z : Fin m → Bool => z x || z y) ∈ S)
    {g : BF m} (hg : g ∈ S) (hgT : ¬Triv g) (hgP : ¬Sym2 x y g)
    (hgc : Triv (precomp (upd t false) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 x y h ∧
      norm (precomp (upd t false) h) = norm (precomp (upd t false) g)) :
    N (S.image (precomp (upd t false))) + 3 ≤ N S := by
  set a : BF m := fun z => z x && z y with ha
  set o : BF m := fun z => z x || z y with ho
  have sa : Sym2 x y a := fun z => by simp [ha, Bool.and_comm]
  have so : Sym2 x y o := fun z => by simp [ho, Bool.or_comm]
  have hag : norm a ≠ norm g := fun e => hgP (closed_norm sym2_op e sa)
  have hog : norm o ≠ norm g := fun e => hgP (closed_norm sym2_op e so)
  have hao : norm a ≠ norm o := and_or_norm_ne hxy
  have ta : Triv (precomp (upd t false) a) := and_upd_triv hxy ht
  have tO : Triv (precomp (upd t false) o) := or_upd_triv hxy ht
  have key := drop_set (upd t false) (upd_atom t false) (S := S) {norm a, norm o, norm g} ?_ ?_
  · have hc : ({norm a, norm o, norm g} : Finset (BF m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hao, hag]), Finset.card_pair hog]
    rwa [hc] at key
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨a, hm, and_not_triv' hxy, rfl⟩
    · exact ⟨o, hM, or_not_triv' hxy, rfl⟩
    · exact ⟨g, hg, hgT, rfl⟩
  · intro f hf hfK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfK
    rcases hfK with e | e | e
    · exact Or.inl ((triv_congr (cmp_congr _ e)).2 ta)
    · exact Or.inl ((triv_congr (cmp_congr _ e)).2 tO)
    · rcases hgc with hT | ⟨h, hh, hhT, hhP, heq⟩
      · exact Or.inl ((triv_congr (cmp_congr _ e)).2 hT)
      · by_cases e1 : norm h = norm a
        · exact Or.inl ((triv_congr (cmp_congr _ e)).2 ((triv_congr heq).1
            ((triv_congr (cmp_congr _ e1)).2 ta)))
        by_cases e2 : norm h = norm o
        · exact Or.inl ((triv_congr (cmp_congr _ e)).2 ((triv_congr heq).1
            ((triv_congr (cmp_congr _ e2)).2 tO)))
        refine Or.inr ⟨h, hh, hhT, ?_, heq.trans (cmp_congr _ e).symm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨e1, e2, fun e3 => hgP (closed_norm sym2_op e3 hhP)⟩

/-- **One class dies** when a variable some non-trivial member depends on is fixed. -/
theorem stepB {m : ℕ} {S : Finset (BF m)} (hS : SL S) (t : Fin m)
    (hex : ∃ f ∈ S, ¬Triv f ∧ ¬IndepOf t f) :
    N (S.image (precomp (upd t false))) + 1 ≤ N S := by
  obtain ⟨g, hg, hgT, hgP, t2, ht2, hgc⟩ :=
    first_bad hS (IndepOf t) (fun _ _ _ => rfl) indepOf_op hex
  have : t2 = t := by
    by_contra h
    exact ht2 fun z c => upd_ne h c z
  subst this
  have key := drop_set (upd t2 false) (upd_atom t2 false) (S := S) {norm g}
    (by simp only [Finset.mem_singleton, forall_eq]; exact ⟨g, hg, hgT, rfl⟩) ?_
  · simpa using key
  · intro f hf hfK
    simp only [Finset.mem_singleton] at hfK
    rcases hgc false with hT | ⟨h, hh, hhT, hhP, heq⟩
    · exact Or.inl ((triv_congr (cmp_congr _ hfK)).2 hT)
    · refine Or.inr ⟨h, hh, hhT, ?_, heq.trans (cmp_congr _ hfK).symm⟩
      simp only [Finset.mem_singleton]
      exact fun e => hgP (closed_norm indepOf_op e hhP)

/-! ### The two-key sorting function -/

/-- `(min, max)` of the two keys. -/
def sort2 (w : ℕ) (z : Fin (2 * w) → Bool) : Fin (2 * w) → Bool :=
  if val (key z 0) ≤ val (key z 1) then z else ofKeys fun i => key z (Equiv.swap 0 1 i)

theorem sort2_rearrangement (w : ℕ) (z : Fin (2 * w) → Bool) : Rearrangement z (sort2 w z) := by
  unfold sort2
  split_ifs
  · exact ⟨Equiv.refl _, fun i => rfl⟩
  · exact ⟨Equiv.swap 0 1, fun i => by simp⟩

theorem sort2_sorted (w : ℕ) (z : Fin (2 * w) → Bool) : SortedKeys (sort2 w z) := by
  unfold sort2 SortedKeys
  split_ifs with h
  · simp [Fin.forall_fin_two, h]
  · simp [Fin.forall_fin_two]
    omega

theorem Sorts.eval_eq_sort2 {σ : Signature} {I : Interpretation σ Bool} {w : ℕ}
    {C : Circuit σ (2 * w) (2 * w)} (h : Sorts I C) (z : Fin (2 * w) → Bool) :
    C.eval I z = sort2 w z :=
  sorted_rearrangement_unique (h z).2 (sort2_sorted w z) (h z).1 (sort2_rearrangement w z)

theorem val_cons : ∀ {w : ℕ} (b : Fin (w + 1) → Bool),
    val b = (b 0).toNat * 2 ^ w + val (fun j : Fin w => b j.succ)
  | 0, b => by simp [val]
  | w + 1, b => by
    have ih := val_cons (fun j : Fin (w + 1) => b j.castSucc)
    have e1 : val b = 2 * val (fun j : Fin (w + 1) => b j.castSucc) +
        (b (Fin.last (w + 1))).toNat := rfl
    have e2 : val (fun j : Fin (w + 1) => b j.succ) =
        2 * val (fun j : Fin w => b j.castSucc.succ) + (b (Fin.last w).succ).toNat := rfl
    rw [e1, e2, ih]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last, pow_succ, Nat.succ_eq_add_one,
      ← Nat.mul_assoc]
    omega

theorem pos_eq_iff {n w : ℕ} {i i' : Fin n} {j j' : Fin w} :
    pos i j = pos i' j' ↔ i = i' ∧ j = j' :=
  ⟨pos_injective, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

theorem val_key_lt {w : ℕ} {z : Fin (2 * (w + 1)) → Bool} {i i' : Fin 2}
    (h0 : z (pos i 0) = false) (h1 : z (pos i' 0) = true) :
    val (key z i) < val (key z i') := by
  rw [val_cons (key z i), val_cons (key z i')]
  have := val_lt (fun j : Fin w => key z i j.succ)
  have e0 : key z i 0 = false := h0
  have e1 : key z i' 0 = true := h1
  rw [e0, e1]
  simp only [Bool.toNat_false, Bool.toNat_true]
  omega

theorem sort2_of_le {w : ℕ} {z : Fin (2 * w) → Bool} (h : val (key z 0) ≤ val (key z 1)) :
    sort2 w z = z := by simp [sort2, h]

theorem sort2_of_gt {w : ℕ} {z : Fin (2 * w) → Bool} (h : val (key z 1) < val (key z 0))
    (i : Fin 2) (j : Fin w) : sort2 w z (pos i j) = z (pos (Equiv.swap 0 1 i) j) := by
  unfold sort2
  split_ifs with h'
  · exact absurd h' (not_le.2 h)
  · rw [ofKeys_pos]
    rfl

/-- The top output bit of the minimum is the AND of the top input bits. -/
theorem sort2_top0 {w : ℕ} (z : Fin (2 * (w + 1)) → Bool) :
    sort2 (w + 1) z (pos 0 0) = (z (pos 0 0) && z (pos 1 0)) := by
  rcases le_or_gt (val (key z 0)) (val (key z 1)) with h | h
  · rw [sort2_of_le h]
    cases hx : z (pos 0 0) <;> cases hy : z (pos 1 0) <;> simp
    have := val_key_lt hy hx
    omega
  · rw [sort2_of_gt h]
    cases hx : z (pos 0 0) <;> cases hy : z (pos 1 0) <;> simp [hy]
    have := val_key_lt hx hy
    omega

/-- The top output bit of the maximum is the OR of the top input bits. -/
theorem sort2_top1 {w : ℕ} (z : Fin (2 * (w + 1)) → Bool) :
    sort2 (w + 1) z (pos 1 0) = (z (pos 0 0) || z (pos 1 0)) := by
  rcases le_or_gt (val (key z 0)) (val (key z 1)) with h | h
  · rw [sort2_of_le h]
    cases hx : z (pos 0 0) <;> cases hy : z (pos 1 0) <;> simp
    have := val_key_lt hy hx
    omega
  · rw [sort2_of_gt h]
    cases hx : z (pos 0 0) <;> cases hy : z (pos 1 0) <;> simp [hx]
    have := val_key_lt hx hy
    omega

/-! ### Peeling the top bit pair -/

/-- Prepend a `0` bit to both keys. -/
def emb0 (w : ℕ) (z : Fin (2 * w) → Bool) : Fin (2 * (w + 1)) → Bool :=
  ofKeys fun i => Fin.cons (α := fun _ => Bool) false (key z i)

@[simp] theorem emb0_zero (w : ℕ) (z : Fin (2 * w) → Bool) (i : Fin 2) :
    emb0 w z (pos i 0) = false := by
  simp [emb0]

@[simp] theorem emb0_succ (w : ℕ) (z : Fin (2 * w) → Bool) (i : Fin 2) (j : Fin w) :
    emb0 w z (pos i j.succ) = z (pos i j) := by
  simp [emb0, key]

theorem emb0_atom (w : ℕ) (p : Fin (2 * (w + 1))) : Atom (fun z => emb0 w z p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  cases j using Fin.cases with
  | zero => exact Or.inl ⟨false, by funext z; simp⟩
  | succ j => exact Or.inr ⟨pos i j, by funext z; simp⟩

theorem val_key_emb0 (w : ℕ) (z : Fin (2 * w) → Bool) (i : Fin 2) :
    val (key (emb0 w z) i) = val (key z i) := by
  rw [val_cons]
  simp [key]
  rfl

theorem sort2_emb0 (w : ℕ) (z : Fin (2 * w) → Bool) (i : Fin 2) (j : Fin w) :
    sort2 (w + 1) (emb0 w z) (pos i j.succ) = sort2 w z (pos i j) := by
  rcases le_or_gt (val (key z 0)) (val (key z 1)) with h | h
  · rw [sort2_of_le h, sort2_of_le (by simpa [val_key_emb0] using h), emb0_succ]
  · rw [sort2_of_gt h, sort2_of_gt (by simpa [val_key_emb0] using h), emb0_succ]

theorem upd_eq_self {m : ℕ} {t : Fin m} {c : Bool} {z : Fin m → Bool} (h : z t = c) :
    upd t c z = z := by
  subst h; simp [upd]

theorem val_eq_zero {w : ℕ} {b : Fin w → Bool} (h : ∀ j, b j = false) : val b = 0 := by
  have : b = fun _ => false := funext h
  rw [this, val_const_false]

theorem val_pos {w : ℕ} {b : Fin w → Bool} {j : Fin w} (h : b j = true) : 0 < val b := by
  by_contra h0
  have e : val b = val (fun _ : Fin w => false) := by rw [val_const_false]; omega
  have := congrFun (val_injective e) j
  simp [h] at this

/-! Values of the second output bit of the minimum. -/

theorem low_lt {w : ℕ} {z : Fin (2 * (w + 2)) → Bool} (hx : z (pos 0 0) = false)
    (hy : z (pos 1 0) = true) : sort2 (w + 2) z (pos 0 1) = z (pos 0 1) := by
  rw [sort2_of_le (val_key_lt hx hy).le]

theorem low_gt {w : ℕ} {z : Fin (2 * (w + 2)) → Bool} (hx : z (pos 0 0) = true)
    (hy : z (pos 1 0) = false) : sort2 (w + 2) z (pos 0 1) = z (pos 1 1) := by
  rw [sort2_of_gt (val_key_lt hy hx)]
  simp

theorem low_zero0 {w : ℕ} {z : Fin (2 * (w + 2)) → Bool} (h : ∀ j, z (pos 0 j) = false) :
    sort2 (w + 2) z (pos 0 1) = false := by
  have h0 : val (key z 0) = 0 := val_eq_zero h
  rw [sort2_of_le (by omega), h]

theorem low_zero1 {w : ℕ} {z : Fin (2 * (w + 2)) → Bool} (h : ∀ j, z (pos 1 j) = false)
    (h1 : z (pos 0 1) = true) : sort2 (w + 2) z (pos 0 1) = false := by
  have h0 : val (key z 1) = 0 := val_eq_zero h
  have h2 : 0 < val (key z 0) := val_pos (j := 1) h1
  rw [sort2_of_gt (by omega)]
  simpa using h 1

set_option linter.unusedSimpArgs false in
/-- Expose the order of the two restrictions and the surviving dependence. -/
theorem step4_split {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    ∃ t t' : Fin (2 * (w + 2)), (t = pos 0 0 ∨ t = pos 1 0) ∧
      (t' = pos 0 0 ∨ t' = pos 1 0) ∧ t ≠ t' ∧
      let U := S.image (precomp (upd t false))
      (∃ f ∈ U, ¬Triv f ∧ ¬IndepOf t' f) ∧ N U + 3 ≤ N S ∧
      N (S.image (precomp (emb0 (w + 1)))) ≤ N (U.image (precomp (upd t' false))) := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  have hm : (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0)) ∈ S := by
    have := hW (pos 0 0)
    rw [funext sort2_top0] at this
    exact this.resolve_left fun h => and_not_triv' hxy (atom_triv h)
  have hM : (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) || z (pos 1 0)) ∈ S := by
    have := hW (pos 1 0)
    rw [funext sort2_top1] at this
    exact this.resolve_left fun h => or_not_triv' hxy (atom_triv h)
  set o : BF (2 * (w + 2)) := fun z => sort2 (w + 2) z (pos 0 1) with ho
  -- the low output is not symmetric
  have hoSym : ¬Sym2 (pos 0 0) (pos 1 0) o := by
    intro h
    have h1 := h (fun p => decide (p = pos 1 0) || decide (p = pos 0 1))
    have e1 := low_gt (w := w)
      (z := fun p => (fun p => decide (p = pos 1 0) || decide (p = pos 0 1))
        (Equiv.swap (pos 0 0) (pos 1 0) p)) (by simp [pos_eq_iff]) (by simp [pos_eq_iff])
    have e2 := low_lt (w := w) (z := fun p => decide (p = pos 1 0) || decide (p = pos 0 1))
      (by simp [pos_eq_iff]) (by simp [pos_eq_iff])
    simp only [ho] at h1
    rw [e1, e2] at h1
    simp [pos_eq_iff, Equiv.swap_apply_def] at h1
  have hoT : ¬Triv o := by
    intro hT
    refine triv_dep_unique hT (by simp [pos_eq_iff]) (i := pos 0 1) (j := pos 1 1) (z := fun p => decide (p = pos 1 0))
      (c := true) (z' := fun p => decide (p = pos 0 0)) (c' := true) ?_ ?_
    · simp only [ho]
      rw [low_lt (by simp [upd, Function.update_apply, pos_eq_iff])
        (by simp [upd, Function.update_apply, pos_eq_iff]),
        low_lt (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      simp [pos_eq_iff]
    · simp only [ho]
      rw [low_gt (by simp [upd, Function.update_apply, pos_eq_iff])
        (by simp [upd, Function.update_apply, pos_eq_iff]),
        low_gt (by simp [pos_eq_iff]) (by simp [pos_eq_iff])]
      simp [pos_eq_iff]
  have hoS : o ∈ S := (hW (pos 0 1)).resolve_left fun h => hoT (atom_triv h)
  -- step 1: three classes
  obtain ⟨g, hg, hgT, hgP, t, ht, hgc⟩ :=
    first_bad hS (Sym2 (pos 0 0) (pos 1 0)) (fun _ _ => rfl) sym2_op ⟨o, hoS, hoT, hoSym⟩
  have ht' : t = pos 0 0 ∨ t = pos 1 0 := by
    by_contra h
    simp only [not_or] at h
    exact ht fun z => by
      change z (Equiv.swap (pos 0 0) (pos 1 0) t) = z t
      rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  have hA := stepA hxy ht' hm hM hg hgT hgP (hgc false)
  -- step 2: one more class
  obtain ⟨t', ht'', hex⟩ : ∃ t', (t' = pos 0 0 ∨ t' = pos 1 0) ∧
      ∃ f ∈ S.image (precomp (upd t false)), ¬Triv f ∧ ¬IndepOf t' f := by
    rcases ht' with rfl | rfl
    · refine ⟨pos 1 0, Or.inr rfl, precomp (upd (pos 0 0) false) o, Finset.mem_image_of_mem _ hoS,
        ?_, ?_⟩
      · intro hT
        refine triv_dep_unique hT (by simp [pos_eq_iff]) (i := pos 1 0) (j := pos 0 1)
          (z := fun p => decide (p = pos 0 1)) (c := true)
          (z' := fun p => decide (p = pos 1 0)) (c' := true) ?_ ?_
        · simp only [ho, precomp]
          rw [low_lt (by simp [upd, Function.update_apply, pos_eq_iff])
            (by simp [upd, Function.update_apply, pos_eq_iff]),
            low_zero1 (by simp [upd, Function.update_apply, pos_eq_iff])
              (by simp [upd, Function.update_apply, pos_eq_iff])]
          simp [upd, Function.update_apply, pos_eq_iff]
        · simp only [ho, precomp]
          rw [low_lt (by simp [upd, Function.update_apply, pos_eq_iff])
            (by simp [upd, Function.update_apply, pos_eq_iff]),
            low_lt (by simp [upd, Function.update_apply, pos_eq_iff])
              (by simp [upd, Function.update_apply, pos_eq_iff])]
          simp [upd, Function.update_apply, pos_eq_iff]
      · intro hI
        have h1 := hI (fun p => decide (p = pos 0 1)) true
        simp only [ho, precomp] at h1
        rw [low_lt (by simp [upd, Function.update_apply, pos_eq_iff])
            (by simp [upd, Function.update_apply, pos_eq_iff]),
          low_zero1 (by simp [upd, Function.update_apply, pos_eq_iff])
            (by simp [upd, Function.update_apply, pos_eq_iff])] at h1
        simp [upd, Function.update_apply, pos_eq_iff] at h1
    · refine ⟨pos 0 0, Or.inl rfl, precomp (upd (pos 1 0) false) o, Finset.mem_image_of_mem _ hoS,
        ?_, ?_⟩
      · intro hT
        refine triv_dep_unique hT (by simp [pos_eq_iff]) (i := pos 0 0) (j := pos 1 1)
          (z := fun p => decide (p = pos 1 1)) (c := true)
          (z' := fun p => decide (p = pos 0 0)) (c' := true) ?_ ?_
        · simp only [ho, precomp]
          rw [low_gt (by simp [upd, Function.update_apply, pos_eq_iff])
            (by simp [upd, Function.update_apply, pos_eq_iff]),
            low_zero0 (by simp [upd, Function.update_apply, pos_eq_iff])]
          simp [upd, Function.update_apply, pos_eq_iff]
        · simp only [ho, precomp]
          rw [low_gt (by simp [upd, Function.update_apply, pos_eq_iff])
            (by simp [upd, Function.update_apply, pos_eq_iff]),
            low_gt (by simp [upd, Function.update_apply, pos_eq_iff])
              (by simp [upd, Function.update_apply, pos_eq_iff])]
          simp [upd, Function.update_apply, pos_eq_iff]
      · intro hI
        have h1 := hI (fun p => decide (p = pos 1 1)) true
        simp only [ho, precomp] at h1
        rw [low_gt (by simp [upd, Function.update_apply, pos_eq_iff])
            (by simp [upd, Function.update_apply, pos_eq_iff]),
          low_zero0 (by simp [upd, Function.update_apply, pos_eq_iff])] at h1
        simp [upd, Function.update_apply, pos_eq_iff] at h1
  -- what is left
  have e : S.image (precomp (emb0 (w + 1))) =
      ((S.image (precomp (upd t false))).image (precomp (upd t' false))).image (precomp (emb0 (w + 1))) := by
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext f z
    have e1 : upd t' false (emb0 (w + 1) z) = emb0 (w + 1) z :=
      upd_eq_self (by rcases ht'' with rfl | rfl <;> simp)
    have e2 : upd t false (emb0 (w + 1) z) = emb0 (w + 1) z :=
      upd_eq_self (by rcases ht' with rfl | rfl <;> simp)
    change f (emb0 (w + 1) z) = f (upd t false (upd t' false (emb0 (w + 1) z)))
    rw [e1, e2]
  have hC := N_cmp_le (emb0 (w + 1)) (emb0_atom (w + 1))
    ((S.image (precomp (upd t false))).image (precomp (upd t' false)))
  have ne : t ≠ t' := by
    rintro rfl
    obtain ⟨_,hf,_,hn⟩ := hex
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hf
    exact hn fun z c => by simp [precomp, upd]
  refine ⟨t,t',ht',ht'',ne,hex,hA,?_⟩
  rw [e]
  exact hC

/-- **Peeling the top bit pair kills four classes.** -/
theorem step4 {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    N (S.image (precomp (emb0 (w + 1)))) + 4 ≤ N S := by
  obtain ⟨t,t',_,_,_,hex,hA,hC⟩ := step4_split hS hW
  have hB := stepB (sl_cmp _ (upd_atom t false) hS) t' hex
  omega

/-- A straight-line family containing the outputs of the two-key sorter has at least `4w - 2`
non-trivial classes. -/
theorem sl_two_key : ∀ (w : ℕ) (S : Finset (BF (2 * w))), SL S →
    (∀ p, IsWire S (fun z => sort2 w z p)) → 4 * w - 2 ≤ N S
  | 0, _, _, _ => by simp
  | 1, S, _, hW => by
    have hxy : (pos 0 0 : Fin (2 * (0 + 1))) ≠ pos 1 0 := fun h => by
      simpa using (pos_injective h).1
    have hm := hW (pos 0 0)
    rw [funext (sort2_top0 (w := 0))] at hm
    have hM := hW (pos 1 0)
    rw [funext (sort2_top1 (w := 0))] at hM
    exact two_le_N (hm.resolve_left fun h => and_not_triv' hxy (atom_triv h))
      (hM.resolve_left fun h => or_not_triv' hxy (atom_triv h))
      (and_not_triv' hxy) (or_not_triv' hxy) (and_or_norm_ne hxy)
  | w + 2, S, hS, hW => by
    have h4 := step4 hS hW
    have ih := sl_two_key (w + 1) (S.image (precomp (emb0 (w + 1))))
      (sl_cmp _ (emb0_atom (w + 1)) hS) (by
        intro p
        obtain ⟨i, j, rfl⟩ := pos_surjective p
        have e : (fun z => sort2 (w + 1) z (pos i j)) =
            precomp (emb0 (w + 1)) (fun z => sort2 (w + 2) z (pos i j.succ)) := by
          funext z; exact (sort2_emb0 (w + 1) z i j).symm
        rw [e]
        exact isWire_cmp _ (emb0_atom (w + 1)) (hW _))
    omega

/-! ### Circuits -/

universe v

/-- **Sorting two `w`-bit keys needs `4 * w - 2` gates** over any fan-in-2 basis. -/
theorem two_key_lower_bound_of_fanIn {σ : Signature.{v}} (I : Interpretation σ Bool) (w : ℕ)
    (C : Circuit σ (2 * w) (2 * w)) (hC : C.FanInAtMost 2) (h : Sorts I C) :
    4 * w - 2 ≤ C.size := by
  have hb := sl_two_key w (gateSet C.program I) (sl_gateSet C.program I hC) (by
    intro p
    have e : (fun z => sort2 w z p) = C.program.wireFunction I (C.outputs p) := by
      funext z
      rw [← h.eval_eq_sort2 z]
      rfl
    rw [e]
    exact isWire_wireFunction _ _ _)
  have hc : (gateSet C.program I).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction I j))
  exact hb.trans ((N_le_card _).trans hc)

/-- **Sorting two `w`-bit keys needs `4 * w - 2` gates** in `B₂`. -/
theorem two_key_lower_bound (w : ℕ) (C : Circuit (fullSignature 2 Bool) (2 * w) (2 * w))
    (h : Sorts B2 C) : 4 * w - 2 ≤ C.size :=
  two_key_lower_bound_of_fanIn B2 w C (fanInAtMost_two_full C.program) h

end SortVsCheck
