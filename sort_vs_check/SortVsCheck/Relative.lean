module

public import SortVsCheck.CheckToSort
public import SortVsCheck.CheckerExact

/-!
# The relative route: a sorter contains a smaller checker

Basis: all 2-input gates (`B2`), size = gate count. Nothing here compares absolute bounds: each
theorem takes an arbitrary sorter and produces a checker with fewer gates.

Method. (1) Restrict some inputs of the sorter to constants so that sortedness of the remaining
inputs can be read off few output wires. (2) Count the classes (gate functions up to complement,
non-trivial) that die under the restriction (`drop_many`, `merge_step`, on top of `drop_set` and
`Mask.drop_one`). (3) `realize`: a straight-line family with `N` classes is computed by a `B₂`
program with `N` gates, every member being available up to complement. This is the converse of
the class-counting lower bounds and turns every class-drop statement into a size-decreasing
circuit transformation.

Proved (no `sorry`):

* `realize`, `circuit_of_sl`: straight-line family ⟶ circuit with one gate per class.
* `checker_of_sorter_two`: for `w ≥ 1`, every sorter `S` of 2 keys of `w + 1` bits yields a checker
  `K` of 2 keys of `w` bits with `|K| + 3 ≤ |S|` (low bits `:= 0, 1`; the low bit of the max is
  `[a' ≤ b']`).
* `checker_of_tagged_sorter`: `n ≥ 2`, `w ≥ 1`, strictly increasing `t`-bit tags `τ` with at least
  two `1` bits: every sorter of `n` keys of `w + t` bits yields a checker of `n` keys of `w` bits
  with `|K| + n * t + 1 ≤ |S| + ones τ`. Semantics in `tag_check`: `x` is sorted iff each output
  position carries a `1` wherever its own tag has a `1`.
* `checker_of_sorter_log`: `n ≥ 3`, `n ≤ 2 ^ t`: `|K| + t + 1 ≤ |S|`.
* `strictSeparation_of_relative`: the open conjectures `LowLevel n` and `CheckStep n` imply
  `StrictSeparation n w` for all `w ≥ 1`. `lowLevel_two`: `LowLevel 2` holds (by absolute bounds).

Not proved: any same-width relative inequality `|K| < |S|`. The gain here is bounded by the
number of fixed inputs (one class per fixed input, plus one merge for two keys); gates outside
the cone of the kept wires are not removed, because a sorter may compute the kept wire from its
other outputs.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-! ## Realization: a straight-line family with `N` classes is a circuit with `N` gates -/

/-- `f` is a literal over the program `p`: a constant, or a unary function of an available
wire. In `B₂` a literal can be read by any later gate at no cost. -/
def Lit {m g : ℕ} (p : Program (fullSignature 2 Bool) m g) (f : BF m) : Prop :=
  (∃ b, f = fun _ => b) ∨ ∃ a ∈ available B2 p, ∃ φ : Bool → Bool, f = fun x => φ (a x)

theorem Lit.mono {m g g' : ℕ} {p : Program (fullSignature 2 Bool) m g}
    {p' : Program (fullSignature 2 Bool) m g'} (h : available B2 p ⊆ available B2 p') {f : BF m}
    (hf : Lit p f) : Lit p' f := by
  rcases hf with hf | ⟨a, ha, φ, rfl⟩
  · exact Or.inl hf
  · exact Or.inr ⟨a, h ha, φ, rfl⟩

theorem Lit.of_mem {m g : ℕ} {p : Program (fullSignature 2 Bool) m g} {f : BF m}
    (hf : f ∈ available B2 p) : Lit p f := Or.inr ⟨f, hf, id, rfl⟩

theorem Lit.comp {m g : ℕ} {p : Program (fullSignature 2 Bool) m g} {f : BF m} (hf : Lit p f)
    (ψ : Bool → Bool) : Lit p (fun x => ψ (f x)) := by
  rcases hf with ⟨b, rfl⟩ | ⟨a, ha, φ, rfl⟩
  · exact Or.inl ⟨ψ b, rfl⟩
  · exact Or.inr ⟨a, ha, fun t => ψ (φ t), rfl⟩

theorem Lit.of_triv {m g : ℕ} (p : Program (fullSignature 2 Bool) m g) {f : BF m} (hf : Triv f) :
    Lit p f := by
  rcases hf with hf | ⟨i, b, rfl⟩
  · exact Or.inl hf
  · exact Or.inr ⟨fun x => x i, inputs_subset_available p ⟨i, rfl⟩, fun t => xor b t, rfl⟩

/-- One gate computes any binary operation of two literals, exactly. -/
theorem Lit.gate {m g : ℕ} {p : Program (fullSignature 2 Bool) m g} {u v : BF m}
    (hu : Lit p u) (hv : Lit p v) (op : Bool → Bool → Bool) :
    ∃ (g₂ : ℕ) (p₂ : Program (fullSignature 2 Bool) m g₂), g₂ ≤ g + 1 ∧
      available B2 p ⊆ available B2 p₂ ∧ (fun x => op (u x) (v x)) ∈ available B2 p₂ := by
  have one : ∀ (a : BF m), a ∈ available B2 p → ∀ ψ : Bool → Bool,
      ∃ (g₂ : ℕ) (p₂ : Program (fullSignature 2 Bool) m g₂), g₂ ≤ g + 1 ∧
        available B2 p ⊆ available B2 p₂ ∧ (fun x => ψ (a x)) ∈ available B2 p₂ := by
    intro a ha ψ
    obtain ⟨g₂, p₂, hg, hk, ho⟩ := b2_gate a a (fun s _ => ψ s) g p (by
      rintro _ (rfl | rfl) <;> exact ha)
    exact ⟨g₂, p₂, hg, hk, ho rfl⟩
  rcases hu with ⟨b, rfl⟩ | ⟨a, ha, φ, rfl⟩
  · rcases hv with ⟨b', rfl⟩ | ⟨a', ha', φ', rfl⟩
    · obtain ⟨g₂, p₂, hg, hk, ho⟩ :=
        Synthesis.full_const (k := 2) (s := available B2 p) (op b b') g p subset_rfl
      exact ⟨g₂, p₂, hg, hk, ho rfl⟩
    · exact one a' ha' (fun s => op b (φ' s))
  · rcases hv with ⟨b', rfl⟩ | ⟨a', ha', φ', rfl⟩
    · exact one a ha (fun s => op (φ s) b')
    · obtain ⟨g₂, p₂, hg, hk, ho⟩ := b2_gate a a' (fun s s' => op (φ s) (φ' s')) g p (by
        rintro _ (rfl | rfl)
        · exact ha
        · exact ha')
      exact ⟨g₂, p₂, hg, hk, ho rfl⟩

theorem N_insert_ge {m : ℕ} (S : Finset (BF m)) (h : BF m) : N S ≤ N (insert h S) := by
  unfold N
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.image_subset_image (Finset.subset_insert _ _)

theorem N_insert_new {m : ℕ} {S : Finset (BF m)} {h : BF m} (hT : ¬Triv h)
    (hnew : ∀ f ∈ S, norm f ≠ norm h) : N S + 1 ≤ N (insert h S) := by
  unfold N
  have hnot : norm h ∉ (S.image norm).filter (fun f => ¬Triv f) := by
    intro hmem
    obtain ⟨f, hf, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hmem).1
    exact hnew f hf e
  rw [← Finset.card_insert_of_notMem hnot]
  refine Finset.card_le_card ?_
  intro k hk
  rcases Finset.mem_insert.1 hk with rfl | hk
  · exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
      by rwa [triv_norm]⟩
  · exact Finset.mem_filter.2 ⟨Finset.image_subset_image (Finset.subset_insert _ _)
      (Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2⟩

/-- **Realization.** A straight-line family `S` is computed by a `B₂` program with at most
`N S` gates (one per non-trivial class up to complement): every wire of the family is a literal
over the program, and one chosen function `f0` whose class occurs in `S` is available exactly. -/
theorem realize {m : ℕ} {S : Finset (BF m)} (hS : SL S) (f0 : BF m) :
    ∃ (g : ℕ) (p : Program (fullSignature 2 Bool) m g), g ≤ N S ∧
      (∀ f, IsWire S f → Lit p f) ∧
      (∀ f ∈ S, ¬Triv f → norm f = norm f0 → f0 ∈ available B2 p) := by
  induction hS with
  | empty =>
    refine ⟨0, .empty, Nat.zero_le _, ?_, by simp⟩
    rintro f (hf | hf)
    · exact Lit.of_triv _ (atom_triv hf)
    · simp at hf
  | @step S op u v _ hu hv ih =>
    obtain ⟨g, p, hg, hlit, htgt⟩ := ih
    set h : BF m := fun x => op (u x) (v x) with hh
    by_cases hT : Triv h
    · refine ⟨g, p, hg.trans (N_insert_ge S h), ?_, ?_⟩
      · rintro f (hf | hf)
        · exact hlit f (Or.inl hf)
        · rcases Finset.mem_insert.1 hf with rfl | hf
          · exact Lit.of_triv _ hT
          · exact hlit f (Or.inr hf)
      · intro f hf hfT hfe
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact absurd hT hfT
        · exact htgt f hf hfT hfe
    by_cases hold : ∃ f' ∈ S, norm f' = norm h
    · obtain ⟨f', hf', e'⟩ := hold
      have hlh : Lit p h := by
        rcases norm_eq_cases e'.symm with e | e
        · rw [e]; exact hlit f' (Or.inr hf')
        · rw [e]; exact (hlit f' (Or.inr hf')).comp (fun t => !t)
      refine ⟨g, p, hg.trans (N_insert_ge S h), ?_, ?_⟩
      · rintro f (hf | hf)
        · exact hlit f (Or.inl hf)
        · rcases Finset.mem_insert.1 hf with rfl | hf
          · exact hlh
          · exact hlit f (Or.inr hf)
      · intro f hf hfT hfe
        rcases Finset.mem_insert.1 hf with rfl | hf
        · exact htgt f' hf' ((triv_congr e').not.2 hfT) (e'.trans hfe)
        · exact htgt f hf hfT hfe
    · have hnew : ∀ f ∈ S, norm f ≠ norm h := fun f hf e => hold ⟨f, hf, e⟩
      have hN := N_insert_new hT hnew
      -- the function the new gate computes: `f0` if it is in the class of `h`, else `h`
      obtain ⟨ψ, hψ, hψ'⟩ : ∃ ψ : Bool → Bool, (norm h = norm f0 → f0 = fun x => ψ (h x)) ∧
          (∀ t, ψ (ψ t) = t) := by
        by_cases e : norm h = norm f0
        · rcases norm_eq_cases e.symm with e1 | e1
          · exact ⟨id, fun _ => e1, fun _ => rfl⟩
          · exact ⟨fun t => !t, fun _ => e1, fun t => by simp⟩
        · exact ⟨id, fun e' => absurd e' e, fun _ => rfl⟩
      obtain ⟨g₂, p₂, hg₂, hk, ho⟩ := Lit.gate (hlit u hu) (hlit v hv) (fun a b => ψ (op a b))
      refine ⟨g₂, p₂, by omega, ?_, ?_⟩
      · rintro f (hf | hf)
        · exact (hlit f (Or.inl hf)).mono hk
        · rcases Finset.mem_insert.1 hf with rfl | hf
          · have := (Lit.of_mem ho).comp ψ
            simpa [hψ', hh] using this
          · exact (hlit f (Or.inr hf)).mono hk
      · intro f hf hfT hfe
        rcases Finset.mem_insert.1 hf with rfl | hf
        · rw [hψ hfe]; exact ho
        · exact hk (htgt f hf hfT hfe)

/-- **Circuit form of realization**: a non-trivial member `f0` of a straight-line family `S` has
a `B₂` circuit with at most `N S` gates. -/
theorem circuit_of_sl {m : ℕ} {S : Finset (BF m)} (hS : SL S) {f0 : BF m} (h0 : f0 ∈ S)
    (hT : ¬Triv f0) :
    ∃ K : Circuit (fullSignature 2 Bool) m 1, K.size ≤ N S ∧ ∀ x, K.eval B2 x 0 = f0 x := by
  obtain ⟨g, p, hg, -, htgt⟩ := realize hS f0
  obtain ⟨wire, hwire⟩ := mem_available.mp (htgt f0 h0 hT rfl)
  exact ⟨⟨p, fun _ => wire⟩, hg, fun x => hwire x⟩

/-! ## Fixing several variables, one class each -/

/-- Fix the variables in `T` to the values given by `c`. -/
def res {m : ℕ} (T : Finset (Fin m)) (c : Fin m → Bool) (z : Fin m → Bool) : Fin m → Bool :=
  fun p => if p ∈ T then c p else z p

theorem res_atom {m : ℕ} (T : Finset (Fin m)) (c : Fin m → Bool) (p : Fin m) :
    Atom (fun z => res T c z p) := by
  by_cases h : p ∈ T
  · exact Or.inl ⟨c p, by funext z; simp [res, h]⟩
  · exact Or.inr ⟨p, by funext z; simp [res, h]⟩

theorem res_insert {m : ℕ} {T : Finset (Fin m)} {t : Fin m} (ht : t ∉ T) (c : Fin m → Bool)
    (z : Fin m → Bool) : res (insert t T) c z = res T c (upd t (c t) z) := by
  funext p
  by_cases hp : p = t
  · subst hp; simp [res, ht]
  · by_cases hpT : p ∈ T <;> simp [res, hp, hpT, upd_ne hp]

/-- **Fixing a set of variables kills one class per variable**, provided that at every stage
some non-trivial member still depends on the next variable. -/
theorem drop_many {m : ℕ} {S : Finset (BF m)} (hS : SL S) (c : Fin m → Bool) :
    ∀ T : Finset (Fin m),
      (∀ T' : Finset (Fin m), T' ⊆ T → ∀ t ∈ T, t ∉ T' →
        ∃ f ∈ S, ¬Triv (precomp (res T' c) f) ∧ ¬IndepOf t (precomp (res T' c) f)) →
      N (S.image (precomp (res T c))) + T.card ≤ N S := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have : S.image (precomp (res ∅ c)) = S := by
      have e : precomp (res (∅ : Finset (Fin m)) c) = id := by
        funext f z
        have : res (∅ : Finset (Fin m)) c z = z := by funext p; simp [res]
        simp [precomp, this]
      rw [e, Finset.image_id]
    simp [this]
  | @insert t T ht ih =>
    intro hyp
    have h1 := ih fun T' hT' s hs hs' =>
      hyp T' (hT'.trans (Finset.subset_insert _ _)) s (Finset.mem_insert_of_mem hs) hs'
    obtain ⟨f, hf, hfT, hfI⟩ := hyp T (Finset.subset_insert _ _) t (Finset.mem_insert_self _ _) ht
    have h2 := Mask.drop_one (sl_cmp _ (res_atom T c) hS) t (c t)
      ⟨precomp (res T c) f, Finset.mem_image_of_mem _ hf, hfT, hfI⟩
    have e : S.image (precomp (res (insert t T) c)) =
        (S.image (precomp (res T c))).image (precomp (upd t (c t))) := by
      rw [Finset.image_image]
      congr 1
      funext f z
      change f (res (insert t T) c z) = f (res T c (upd t (c t) z))
      rw [res_insert ht]
    rw [e, Finset.card_insert_of_notMem ht]
    omega

/-! ## ANDing literals -/

/-- The AND of a list of functions. -/
def allFn {m : ℕ} (l : List (BF m)) : BF m := fun x => l.all fun f => f x

theorem lit_allFn {m : ℕ} : ∀ (l : List (BF m)) {g : ℕ} (p : Program (fullSignature 2 Bool) m g),
    (∀ f ∈ l, Lit p f) →
    ∃ (g₂ : ℕ) (p₂ : Program (fullSignature 2 Bool) m g₂), (l ≠ [] → g₂ + 1 ≤ g + l.length) ∧
      available B2 p ⊆ available B2 p₂ ∧ Lit p₂ (allFn l)
  | [], g, p, _ => ⟨g, p, by simp, subset_rfl, Or.inl ⟨true, by funext x; simp [allFn]⟩⟩
  | [f], g, p, h => ⟨g, p, by simp, subset_rfl, by
      have e : allFn [f] = f := by funext x; simp [allFn]
      rw [e]; exact h f (by simp)⟩
  | f :: f' :: l, g, p, h => by
    obtain ⟨g₂, p₂, hg, hk, hl⟩ := lit_allFn (f' :: l) p fun x hx => h x (by simp [hx])
    have hg' := hg (by simp)
    obtain ⟨g₃, p₃, hg₃, hk₃, ho⟩ := Lit.gate ((h f (by simp)).mono hk) hl and
    refine ⟨g₃, p₃, ?_, hk.trans hk₃, ?_⟩
    · intro _; simp only [List.length_cons] at hg' ⊢; omega
    · have e : allFn (f :: f' :: l) = fun x => f x && allFn (f' :: l) x := by
        funext x; simp [allFn]
      rw [e]; exact Lit.of_mem ho

/-- The AND of `k ≥ 2` literals is available exactly after `k - 1` more gates. -/
theorem exact_allFn {m : ℕ} (l : List (BF m)) (hl : 2 ≤ l.length) {g : ℕ}
    (p : Program (fullSignature 2 Bool) m g) (h : ∀ f ∈ l, Lit p f) :
    ∃ (g₂ : ℕ) (p₂ : Program (fullSignature 2 Bool) m g₂), g₂ + 1 ≤ g + l.length ∧
      allFn l ∈ available B2 p₂ := by
  match l, hl, h with
  | f :: f' :: l, _, h =>
    obtain ⟨g₂, p₂, hg, hk, hl⟩ := lit_allFn (f' :: l) p fun x hx => h x (by simp [hx])
    have hg' := hg (by simp)
    obtain ⟨g₃, p₃, hg₃, hk₃, ho⟩ := Lit.gate ((h f (by simp)).mono hk) hl and
    refine ⟨g₃, p₃, ?_, ?_⟩
    · simp only [List.length_cons] at hg' ⊢; omega
    · have e : allFn (f :: f' :: l) = fun x => f x && allFn (f' :: l) x := by
        funext x; simp [allFn]
      rw [e]; exact ho

/-! ## Tagged keys -/

theorem val_append : ∀ {t w : ℕ} (a : Fin w → Bool) (b : Fin t → Bool),
    val (Fin.append a b) = val a * 2 ^ t + val b
  | 0, w, a, b => by
    have e : Fin.append a b = a := by
      funext j
      exact Fin.append_left a b j
    have e2 : val b = 0 := rfl
    rw [e2]
    change val (Fin.append a b) = _
    rw [e]; simp
  | t + 1, w, a, b => by
    have ih := val_append a (fun j : Fin t => b j.castSucc)
    have e1 : val (Fin.append a b) = 2 * val (fun j : Fin (w + t) => Fin.append a b j.castSucc) +
        (Fin.append a b (Fin.last (w + t))).toNat := rfl
    have e2 : val b = 2 * val (fun j : Fin t => b j.castSucc) + (b (Fin.last t)).toNat := rfl
    have e3 : (fun j : Fin (w + t) => Fin.append a b j.castSucc) =
        Fin.append a (fun j : Fin t => b j.castSucc) := by
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left]
        exact Fin.append_left a b i
      · rw [Fin.append_right]
        exact Fin.append_right a b i.castSucc
    have e4 : Fin.append a b (Fin.last (w + t)) = b (Fin.last t) :=
      Fin.append_right a b (Fin.last t)
    rw [e1, e2, e3, e4, ih, pow_succ]
    ring

/-- Append the tag `τ i` (as least significant bits) to key `i`. -/
def tagIn {n w t : ℕ} (τ : Fin n → Fin t → Bool) (x : Fin (n * w) → Bool) :
    Fin (n * (w + t)) → Bool :=
  ofKeys fun i => Fin.append (key x i) (τ i)

@[simp] theorem tagIn_data {n w t : ℕ} (τ : Fin n → Fin t → Bool) (x : Fin (n * w) → Bool)
    (i : Fin n) (j : Fin w) : tagIn τ x (pos i (Fin.castAdd t j)) = x (pos i j) := by
  simp [tagIn, key]

@[simp] theorem tagIn_tag {n w t : ℕ} (τ : Fin n → Fin t → Bool) (x : Fin (n * w) → Bool)
    (i : Fin n) (c : Fin t) : tagIn τ x (pos i (Fin.natAdd w c)) = τ i c := by
  simp [tagIn]

theorem tagIn_atom {n w t : ℕ} (τ : Fin n → Fin t → Bool) (p : Fin (n * (w + t))) :
    Atom (fun x => tagIn τ x p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  refine Fin.addCases (fun j => ?_) (fun c => ?_) j
  · exact Or.inr ⟨pos i j, by funext x; simp⟩
  · exact Or.inl ⟨τ i c, by funext x; simp⟩

/-- A key is its data part followed by its tag part. -/
theorem key_split {n w t : ℕ} (y : Fin (n * (w + t)) → Bool) (i : Fin n) :
    key y i = Fin.append (fun j : Fin w => y (pos i (Fin.castAdd t j)))
      (fun c : Fin t => y (pos i (Fin.natAdd w c))) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun c => ?_) j
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

/-- The tag variables. -/
def tagVars (n w t : ℕ) : Finset (Fin (n * (w + t))) :=
  Finset.univ.image fun ic : Fin n × Fin t => pos ic.1 (Fin.natAdd w ic.2)

theorem card_tagVars (n w t : ℕ) : (tagVars n w t).card = n * t := by
  unfold tagVars
  rw [Finset.card_image_of_injective]
  · simp
  · rintro ⟨i, c⟩ ⟨i', c'⟩ h
    obtain ⟨h1, h2⟩ := pos_injective h
    rw [Fin.natAdd_inj] at h2
    exact Prod.ext h1 h2

theorem data_notMem_tagVars {n w t : ℕ} (i : Fin n) (j : Fin w) :
    pos i (Fin.castAdd t j) ∉ tagVars n w t := by
  intro h
  obtain ⟨⟨i', c⟩, -, e⟩ := Finset.mem_image.1 h
  have := congrArg Fin.val (pos_injective e).2
  simp at this
  omega

theorem res_tagIn {n w t : ℕ} (τ : Fin n → Fin t → Bool) (T' : Finset (Fin (n * (w + t))))
    (hT' : T' ⊆ tagVars n w t) (x : Fin (n * w) → Bool) :
    res T' (tagIn τ fun _ => false) (tagIn τ x) = tagIn τ x := by
  funext p
  unfold res
  split_ifs with h
  · obtain ⟨⟨i, c⟩, -, rfl⟩ := Finset.mem_image.1 (hT' h)
    simp
  · rfl

/-- A key strictly larger than all others is the last output key. -/
theorem IsSort.last_of_max {n W : ℕ} {F : (Fin (n * W) → Bool) → Fin (n * W) → Bool}
    (hF : IsSort F) {z : Fin (n * W) → Bool} {i : Fin n}
    (hz : ∀ k, k ≠ i → val (key z k) < val (key z i)) (l : Fin n) (hl : l.val + 1 = n) :
    key (F z) l = key z i := by
  obtain ⟨π, hπ⟩ := (hF z).1
  have : π l = i := by
    by_contra hne
    have h1 := hz (π l) hne
    have h2 := (hF z).2 (π.symm i) l (Fin.le_def.2 (by have := (π.symm i).isLt; omega))
    rw [hπ, hπ, π.apply_symm_apply] at h2
    omega
  rw [hπ, this]

/-- If the data bits of key `k` are all `[k = i]`, key `i` is the strict maximum. -/
theorem max_of_data {n w t : ℕ} (hw : 1 ≤ w) {y : Fin (n * (w + t)) → Bool} {i : Fin n}
    (hy : ∀ k (j : Fin w), y (pos k (Fin.castAdd t j)) = decide (k = i)) (k : Fin n) (hk : k ≠ i) :
    val (key y k) < val (key y i) := by
  rw [key_split y k, key_split y i, val_append, val_append]
  have e1 : (fun j : Fin w => y (pos k (Fin.castAdd t j))) = fun _ => false := by
    funext j; rw [hy]; simp [hk]
  have e2 : 0 < val (fun j : Fin w => y (pos i (Fin.castAdd t j))) :=
    val_pos (j := ⟨0, hw⟩) (by rw [hy]; simp)
  rw [e1, val_const_false]
  have h3 := val_lt (fun c : Fin t => y (pos k (Fin.natAdd w c)))
  have h4 : 2 ^ t ≤ val (fun j : Fin w => y (pos i (Fin.castAdd t j))) * 2 ^ t :=
    Nat.le_mul_of_pos_left _ e2
  omega

/-- The input whose key `i` has all data bits `1`; everything else is `0`. -/
def zmax {n w t : ℕ} (i : Fin n) : Fin (n * (w + t)) → Bool :=
  ofKeys fun k => Fin.append (fun _ : Fin w => decide (k = i)) (fun _ : Fin t => false)

/-- **A tag variable not yet fixed is still read by a non-trivial output**: the tag bit `c` of
the last output key. -/
theorem tag_dep {n w t : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w)
    {F : (Fin (n * (w + t)) → Bool) → Fin (n * (w + t)) → Bool} (hF : IsSort F)
    {T' : Finset (Fin (n * (w + t)))} (hT' : T' ⊆ tagVars n w t) (c0 : Fin (n * (w + t)) → Bool)
    (i : Fin n) (c : Fin t) (ht : pos i (Fin.natAdd w c) ∉ T') (l : Fin n) (hl : l.val + 1 = n) :
    ¬Triv (precomp (res T' c0) fun z => F z (pos l (Fin.natAdd w c))) ∧
      ¬IndepOf (pos i (Fin.natAdd w c)) (precomp (res T' c0) fun z => F z (pos l (Fin.natAdd w c))) := by
  set t0 := pos i (Fin.natAdd w c) with ht0
  set o : BF (n * (w + t)) := precomp (res T' c0) fun z => F z (pos l (Fin.natAdd w c)) with ho
  -- value of `o` when key `k` has the maximal data
  have hval : ∀ (k : Fin n) (b : Bool), o (upd t0 b (zmax k)) =
      res T' c0 (upd t0 b (zmax k)) (pos k (Fin.natAdd w c)) := by
    intro k b
    have hy : ∀ k' (j : Fin w), res T' c0 (upd t0 b (zmax k)) (pos k' (Fin.castAdd t j)) =
        decide (k' = k) := by
      intro k' j
      have h1 : pos k' (Fin.castAdd t j) ∉ T' := fun h => data_notMem_tagVars k' j (hT' h)
      have h2 : pos k' (Fin.castAdd t j) ≠ t0 := by
        intro h
        have := congrArg Fin.val (pos_injective h).2
        simp at this
        omega
      simp [res, h1, upd_ne h2, zmax]
    have := hF.last_of_max (max_of_data hw hy) l hl
    exact congrFun this (Fin.natAdd w c)
  have hi : ∀ b, o (upd t0 b (zmax i)) = b := by
    intro b
    rw [hval]
    simp [res, ← ht0, ht]
  obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  have hk' : ∀ b, o (upd t0 b (zmax k)) = o (upd t0 false (zmax k)) := by
    intro b
    rw [hval, hval]
    have h2 : pos k (Fin.natAdd w c) ≠ t0 := fun h => hk (pos_injective h).1
    simp [res, upd_ne h2]
  constructor
  · rintro (⟨b, hb⟩ | ⟨q, b, hb⟩)
    · have h1 := hi true
      have h2 := hi false
      rw [hb] at h1 h2
      rw [h1] at h2; cases h2
    · by_cases hq : q = t0
      · have h1 := hk' true
        rw [hb] at h1
        simp [hq] at h1
      · have h1 := hi true
        have h2 := hi false
        rw [hb] at h1 h2
        simp only [upd_ne hq] at h1 h2
        rw [h1] at h2; cases h2
  · intro hI
    have h1 := hI (zmax i) true
    have h2 := hI (zmax i) false
    rw [hi] at h1 h2
    rw [← h1] at h2; cases h2

theorem key_tagIn {n w t : ℕ} (τ : Fin n → Fin t → Bool) (x : Fin (n * w) → Bool) (i : Fin n) :
    key (tagIn τ x) i = Fin.append (key x i) (τ i) := by
  simp [tagIn]

/-- **Sortedness is read off the output tags.** With strictly increasing tags, the keys of `x`
are sorted iff every output position `i` carries a `1` at each tag bit where `τ i` has a `1`. -/
theorem tag_check {n w t : ℕ} {F : (Fin (n * (w + t)) → Bool) → Fin (n * (w + t)) → Bool}
    (hF : IsSort F) (τ : Fin n → Fin t → Bool)
    (hτ : ∀ i j : Fin n, i < j → val (τ i) < val (τ j)) (x : Fin (n * w) → Bool) :
    (∀ i c, τ i c = true → F (tagIn τ x) (pos i (Fin.natAdd w c)) = true) ↔ SortedKeys x := by
  have hinj : ∀ i j : Fin n, τ i = τ j → i = j := by
    intro i j h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · have := hτ i j h1; rw [h] at this; omega
    · exact h1
    · have := hτ j i h1; rw [h] at this; omega
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := (hF (tagIn τ x)).1
    have htag : ∀ p c, F (tagIn τ x) (pos p (Fin.natAdd w c)) = τ (π p) c := by
      intro p c
      have := congrFun (hπ p) (Fin.natAdd w c)
      change F (tagIn τ x) (pos p (Fin.natAdd w c)) = tagIn τ x (pos (π p) (Fin.natAdd w c)) at this
      rw [this, tagIn_tag]
    have hfix : ∀ p, π p = p := by
      intro p
      apply hinj
      funext c
      set A : Finset (Fin n) := Finset.univ.filter fun q => τ q c = true with hA
      have hsub : A.image π ⊆ A := by
        intro q hq
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
        have h1 := h q' c (Finset.mem_filter.1 hq').2
        rw [htag] at h1
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
      have heq : A.image π = A :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ π.injective])
      cases hp : τ p c
      · by_contra hne
        have hmem : π p ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hne⟩
        rw [← heq] at hmem
        obtain ⟨q', hq', e⟩ := Finset.mem_image.1 hmem
        rw [π.injective e] at hq'
        have := (Finset.mem_filter.1 hq').2
        rw [hp] at this; cases this
      · have h1 := h p c hp
        rwa [htag] at h1
    have hself : F (tagIn τ x) = tagIn τ x := ext_of_key fun i => by rw [hπ, hfix]
    have hs := (hF (tagIn τ x)).2
    rw [hself] at hs
    intro i j hij
    have := hs i j hij
    rw [key_tagIn, key_tagIn, val_append, val_append] at this
    by_contra hlt
    have h1 : val (key x j) + 1 ≤ val (key x i) := by omega
    have h2 := Nat.mul_le_mul_right (2 ^ t) h1
    rw [Nat.add_mul, one_mul] at h2
    have h3 := val_lt (τ i)
    have h4 := val_lt (τ j)
    omega
  · intro h
    have hs : SortedKeys (tagIn τ x) := by
      intro i j hij
      rw [key_tagIn, key_tagIn, val_append, val_append]
      have h1 := Nat.mul_le_mul_right (2 ^ t) (h i j hij)
      rcases eq_or_lt_of_le hij with e | e
      · rw [e]
      · have := hτ i j e
        omega
    have hself : F (tagIn τ x) = tagIn τ x :=
      sorted_rearrangement_unique (hF (tagIn τ x)).2 hs (hF (tagIn τ x)).1 ⟨1, fun _ => rfl⟩
    intro i c hc
    rw [hself, tagIn_tag, hc]

/-- Number of `1` bits in the tags. -/
def ones {n t : ℕ} (τ : Fin n → Fin t → Bool) : ℕ :=
  (Finset.univ.filter fun ic : Fin n × Fin t => τ ic.1 ic.2 = true).card

/-- **Sorter ⟶ checker by tagging (general `n`).** Let `τ` assign strictly increasing `t`-bit
tags to the `n` positions, with at least two `1` bits in total. From any `B₂` sorter `S` of `n`
keys of `w + t` bits we get a `B₂` checker `K` of `n` keys of `w` bits with
`|K| + n * t + 1 ≤ |S| + ones τ`: the `n * t` tag inputs are fixed (one class of gates dies per
tag input), and `ones τ - 1` AND gates read sortedness off the output tags. -/
theorem checker_of_tagged_sorter {n w t : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) (τ : Fin n → Fin t → Bool)
    (hτ : ∀ i j : Fin n, i < j → val (τ i) < val (τ j)) (hO : 2 ≤ ones τ)
    (S : Circuit (fullSignature 2 Bool) (n * (w + t)) (n * (w + t))) (hS : Sorts B2 S) :
    ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K ∧
      K.size + n * t + 1 ≤ S.size + ones τ := by
  have hF : IsSort (S.eval B2) := hS
  have hc : (gateSet S.program B2).card ≤ S.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin S.size)))
      (f := fun j => S.program.gateFunction B2 j))
  set G := gateSet S.program B2 with hGdef
  have hG : SL G := sl_gateSet S.program B2 (fanInAtMost_two_full S.program)
  have hW : ∀ p, IsWire G (fun z => S.eval B2 z p) := fun p =>
    isWire_wireFunction S.program B2 (S.outputs p)
  let l : Fin n := ⟨n - 1, by omega⟩
  have hdrop := drop_many hG (tagIn τ fun _ => false) (tagVars n w t) (by
    intro T' hT' q hq hq'
    obtain ⟨⟨i, c⟩, -, rfl⟩ := Finset.mem_image.1 hq
    have hd := tag_dep hn hw hF hT' (tagIn τ fun _ => false) i c hq' l (by simp [l]; omega)
    refine ⟨fun z => S.eval B2 z (pos l (Fin.natAdd w c)), ?_, hd⟩
    rcases hW (pos l (Fin.natAdd w c)) with h | h
    · exact absurd (triv_cmp _ (res_atom _ _) (atom_triv h)) hd.1
    · exact h)
  rw [card_tagVars] at hdrop
  set G1 := G.image (precomp (res (tagVars n w t) (tagIn τ fun _ => false))) with hG1
  have e2 : G.image (precomp (tagIn τ)) = G1.image (precomp (tagIn τ)) := by
    rw [hG1, Finset.image_image]
    congr 1
    funext f x
    change f (tagIn τ x) = f (res _ _ (tagIn τ x))
    rw [res_tagIn τ _ subset_rfl]
  have h2 := N_cmp_le (tagIn τ) (tagIn_atom τ) G1
  rw [← e2] at h2
  have hG2 : SL (G.image (precomp (tagIn τ))) := sl_cmp _ (tagIn_atom τ) hG
  obtain ⟨g, p, hg, hlit, -⟩ := realize hG2 (fun _ => false)
  let o : Fin n × Fin t → BF (n * w) := fun ic x =>
    S.eval B2 (tagIn τ x) (pos ic.1 (Fin.natAdd w ic.2))
  have ho : ∀ ic, Lit p (o ic) := fun ic => hlit _ (isWire_cmp _ (tagIn_atom τ) (hW _))
  let L := (Finset.univ.filter fun ic : Fin n × Fin t => τ ic.1 ic.2 = true).toList.map o
  have hL : L.length = ones τ := by simp [L, ones]
  obtain ⟨g₂, p₂, hg₂, hav⟩ := exact_allFn L (by omega) p (by
    intro f hf
    obtain ⟨ic, -, rfl⟩ := List.mem_map.1 hf
    exact ho ic)
  obtain ⟨wire, hwire⟩ := mem_available.mp hav
  refine ⟨⟨p₂, fun _ => wire⟩, fun x => ?_, ?_⟩
  · change p₂.trace B2 x wire = true ↔ _
    rw [hwire x, ← tag_check hF τ hτ x]
    simp [allFn, L, o]
  · change g₂ + n * t + 1 ≤ S.size + ones τ
    have := N_le_card G
    omega

/-! ## Two keys: one more class dies (the two low outputs merge) -/

theorem dep_not_indep {m : ℕ} {f : BF m} {t : Fin m} {z : Fin m → Bool}
    (h : f (upd t true z) ≠ f (upd t false z)) : ¬IndepOf t f := fun hI =>
  h ((hI z true).trans (hI z false).symm)

/-- A function that reads `t` at one point and ignores it at another is not trivial. -/
theorem dep_not_triv {m : ℕ} {f : BF m} {t : Fin m} {z z' : Fin m → Bool}
    (h : f (upd t true z) ≠ f (upd t false z)) (h' : f (upd t true z') = f (upd t false z')) :
    ¬Triv f := by
  rintro (⟨b, rfl⟩ | ⟨q, b, rfl⟩)
  · exact h rfl
  · by_cases hq : q = t
    · subst hq; simp at h'
    · simp [upd_ne hq] at h

/-- **Two classes die** when `y := c` makes two distinct classes, both depending on `y`, merge:
the first gate depending on `y`, and one of the two merging classes. -/
theorem merge_step {m : ℕ} {S : Finset (BF m)} (hS : SL S) (y : Fin m) (c : Bool) {A B : BF m}
    (hA : A ∈ S) (hB : B ∈ S) (hAT : ¬Triv A) (hBT : ¬Triv B) (hAy : ¬IndepOf y A)
    (hBy : ¬IndepOf y B) (hne : norm A ≠ norm B)
    (hmerge : norm (precomp (upd y c) A) = norm (precomp (upd y c) B)) :
    N (S.image (precomp (upd y c))) + 2 ≤ N S := by
  obtain ⟨g, hg, hgT, hgP, t, ht, hgc⟩ :=
    first_bad hS (IndepOf y) (fun _ _ _ => rfl) indepOf_op ⟨A, hA, hAT, hAy⟩
  have : t = y := by
    by_contra h
    exact ht fun z c => upd_ne h c z
  subst this
  have key : ∀ X X' : BF m, X ∈ S → ¬Triv X → ¬IndepOf t X → X' ∈ S → ¬Triv X' →
      norm X' ≠ norm X → norm (precomp (upd t c) X') = norm (precomp (upd t c) X) →
      norm X ≠ norm g → N (S.image (precomp (upd t c))) + 2 ≤ N S := by
    intro X X' hX hXT hXy hX' hX'T hXX' hm hXg
    have key := drop_set (upd t c) (upd_atom t c) (S := S) {norm g, norm X} ?_ ?_
    · rwa [Finset.card_pair (Ne.symm hXg)] at key
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact ⟨g, hg, hgT, rfl⟩
      · exact ⟨X, hX, hXT, rfl⟩
    · intro f hf hfK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfK
      have hnotK : ∀ h : BF m, IndepOf t h → norm h ∉ ({norm g, norm X} : Finset (BF m)) := by
        intro h hhP hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with e | e
        · exact hgP (closed_norm indepOf_op e hhP)
        · exact hXy (closed_norm indepOf_op e hhP)
      rcases hfK with e | e
      · rcases hgc c with hT | ⟨h, hh, hhT, hhP, heq⟩
        · exact Or.inl ((triv_congr (cmp_congr _ e)).2 hT)
        · exact Or.inr ⟨h, hh, hhT, hnotK h hhP, heq.trans (cmp_congr _ e).symm⟩
      · by_cases e' : norm X' = norm g
        · have e3 : norm (precomp (upd t c) g) = norm (precomp (upd t c) f) :=
            (cmp_congr _ e').symm.trans (hm.trans (cmp_congr _ e).symm)
          rcases hgc c with hT | ⟨h, hh, hhT, hhP, heq⟩
          · exact Or.inl ((triv_congr e3).1 hT)
          · exact Or.inr ⟨h, hh, hhT, hnotK h hhP, heq.trans e3⟩
        · refine Or.inr ⟨X', hX', hX'T, ?_, hm.trans (cmp_congr _ e).symm⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨e', hXX'⟩
  by_cases e : norm A = norm g
  · exact key B A hB hBT hBy hA hAT hne hmerge (fun e' => hne (e.trans e'.symm))
  · exact key A B hA hAT hAy hB hBT (Ne.symm hne) hmerge.symm e

/-- The tags `0, 1` for two keys. -/
def tau2 : Fin 2 → Fin 1 → Bool := fun i _ => decide (i = 1)

theorem tau2_mono : ∀ i j : Fin 2, i < j → val (tau2 i) < val (tau2 j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [tau2, val] at hij ⊢

/-- **Two keys: a `(w+1)`-bit sorter contains a `w`-bit checker, three gates smaller.**
Restrict the least significant bits to `a_w := 0`, `b_w := 1`; the least significant bit of the
maximum is then `[a' ≤ b']`. Fixing `a_w` kills one class, fixing `b_w` kills two (the first
gate reading `b_w`, and the low bit of the minimum, which becomes the complement of the low bit of
the maximum). The surviving classes are realized by one gate each. -/
theorem checker_of_sorter_two {w : ℕ} (hw : 1 ≤ w)
    (S : Circuit (fullSignature 2 Bool) (2 * (w + 1)) (2 * (w + 1))) (hS : Sorts B2 S) :
    ∃ K : Circuit (fullSignature 2 Bool) (2 * w) 1, ChecksSorted B2 K ∧ K.size + 3 ≤ S.size := by
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hF : IsSort (S.eval B2) := hS
  have hc : (gateSet S.program B2).card ≤ S.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin S.size)))
      (f := fun j => S.program.gateFunction B2 j))
  set G := gateSet S.program B2 with hGdef
  have hG : SL G := sl_gateSet S.program B2 (fanInAtMost_two_full S.program)
  have hW : ∀ p, IsWire G (fun z => S.eval B2 z p) := fun p =>
    isWire_wireFunction S.program B2 (S.outputs p)
  set lst : Fin (w + 1 + 1) := Fin.natAdd (w + 1) (0 : Fin 1) with hlst
  have hl0 : lst ≠ 0 := fun h => by simpa [hlst] using congrArg Fin.val h
  set x : Fin (2 * (w + 1 + 1)) := pos 0 lst with hx
  set y : Fin (2 * (w + 1 + 1)) := pos 1 lst with hy
  have hxy : x ≠ y := by simp [hx, hy, pos_eq_iff]
  set M : BF (2 * (w + 1 + 1)) := fun z => S.eval B2 z y with hM
  set mn : BF (2 * (w + 1 + 1)) := fun z => S.eval B2 z x with hmn
  let zt : Fin 2 → Fin (2 * (w + 1 + 1)) → Bool := fun i p => decide (p = pos i 0)
  -- values at the test points
  have top : ∀ (i k : Fin 2) (cx cy : Bool), upd x cx (upd y cy (zt i)) (pos k 0) = decide (k = i) := by
    intro i k cx cy
    have h1 : pos k (0 : Fin (w + 1 + 1)) ≠ x := by simp [hx, pos_eq_iff, Ne.symm hl0]
    have h2 : pos k (0 : Fin (w + 1 + 1)) ≠ y := by simp [hy, pos_eq_iff, Ne.symm hl0]
    simp [upd_ne h1, upd_ne h2, zt, pos_eq_iff]
  have atx : ∀ (z : Fin (2 * (w + 1 + 1)) → Bool) (cx cy : Bool), upd x cx (upd y cy z) x = cx := by
    intro z cx cy; simp
  have aty : ∀ (z : Fin (2 * (w + 1 + 1)) → Bool) (cx cy : Bool), upd x cx (upd y cy z) y = cy := by
    intro z cx cy; rw [upd_ne (Ne.symm hxy)]; simp
  have le_pt : ∀ cx cy, M (upd x cx (upd y cy (zt 1))) = cy ∧ mn (upd x cx (upd y cy (zt 1))) = cx := by
    intro cx cy
    have hlt := val_key_lt (z := upd x cx (upd y cy (zt 1))) (i := 0) (i' := 1)
      (by rw [top]; simp) (by rw [top]; simp)
    have e := hS.eval_eq_sort2 (upd x cx (upd y cy (zt 1)))
    rw [sort2_of_le hlt.le] at e
    simp only [hM, hmn, e]
    exact ⟨aty _ _ _, atx _ _ _⟩
  have gt_pt : ∀ cx cy, M (upd x cx (upd y cy (zt 0))) = cx ∧ mn (upd x cx (upd y cy (zt 0))) = cy := by
    intro cx cy
    have hlt := val_key_lt (z := upd x cx (upd y cy (zt 0))) (i := 1) (i' := 0)
      (by rw [top]; simp) (by rw [top]; simp)
    have e := hS.eval_eq_sort2 (upd x cx (upd y cy (zt 0)))
    have e1 := (congrFun e y).trans (sort2_of_gt hlt 1 lst)
    have e0 := (congrFun e x).trans (sort2_of_gt hlt 0 lst)
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at e0 e1
    exact ⟨e1.trans (atx _ _ _), e0.trans (aty _ _ _)⟩
  -- under `x := 0`, `y := 1` the two low outputs are complementary
  have compl : ∀ z, mn (upd x false (upd y true z)) = !M (upd x false (upd y true z)) := by
    intro z
    have e := hS.eval_eq_sort2 (upd x false (upd y true z))
    rcases le_or_gt (val (key (upd x false (upd y true z)) 0))
        (val (key (upd x false (upd y true z)) 1)) with h | h
    · rw [sort2_of_le h] at e
      simp only [hM, hmn, e, atx, aty]; rfl
    · have e1 := (congrFun e y).trans (sort2_of_gt h 1 lst)
      have e0 := (congrFun e x).trans (sort2_of_gt h 0 lst)
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at e0 e1
      have e1' : M (upd x false (upd y true z)) = false := e1.trans (atx _ _ _)
      have e0' : mn (upd x false (upd y true z)) = true := e0.trans (aty _ _ _)
      rw [e1', e0']; rfl
  -- `M` and `mn` are gates
  have hMx : M (upd x true (upd y false (zt 0))) ≠ M (upd x false (upd y false (zt 0))) := by
    rw [(gt_pt true false).1, (gt_pt false false).1]; simp
  have hMT : ¬Triv M := dep_not_triv hMx (z' := upd y false (zt 1))
    (by rw [(le_pt true false).1, (le_pt false false).1])
  have hMG : M ∈ G := (hW y).resolve_left fun h => hMT (atom_triv h)
  -- the family after `x := 0`
  set Ga := G.image (precomp (upd x false)) with hGa
  have hGaSL : SL Ga := sl_cmp _ (upd_atom x false) hG
  have h1 : N Ga + 1 ≤ N G := Mask.drop_one hG x false ⟨M, hMG, hMT, dep_not_indep hMx⟩
  set Ma : BF (2 * (w + 1 + 1)) := precomp (upd x false) M with hMa
  set ma : BF (2 * (w + 1 + 1)) := precomp (upd x false) mn with hma
  have comm : ∀ (c : Bool) (z : Fin (2 * (w + 1 + 1)) → Bool),
      upd x false (upd y c z) = upd y c (upd x false z) := fun c z => upd_comm hxy false c z
  have hMay : Ma (upd y true (zt 1)) ≠ Ma (upd y false (zt 1)) := by
    simp only [hMa, precomp]
    rw [(le_pt false true).1, (le_pt false false).1]; simp
  have hMaT : ¬Triv Ma := dep_not_triv hMay (z' := zt 0) (by
    simp only [hMa, precomp]
    rw [(gt_pt false true).1, (gt_pt false false).1])
  have hmay : ma (upd y true (zt 0)) ≠ ma (upd y false (zt 0)) := by
    simp only [hma, precomp]
    rw [(gt_pt false true).2, (gt_pt false false).2]; simp
  have hmaT : ¬Triv ma := dep_not_triv hmay (z' := zt 1) (by
    simp only [hma, precomp]
    rw [(le_pt false true).2, (le_pt false false).2])
  have hmnG : mn ∈ G := (hW x).resolve_left fun h =>
    hmaT (triv_cmp _ (upd_atom x false) (atom_triv h))
  have hne : norm Ma ≠ norm ma := by
    intro e
    rcases norm_eq_cases e with e | e
    · have := congrFun e (upd y true (zt 1))
      simp only [hMa, hma, precomp] at this
      rw [(le_pt false true).1, (le_pt false true).2] at this
      cases this
    · have := congrFun e (upd y false (zt 1))
      simp only [hMa, hma, precomp] at this
      rw [(le_pt false false).1, (le_pt false false).2] at this
      cases this
  have hmerge : norm (precomp (upd y true) Ma) = norm (precomp (upd y true) ma) := by
    have e : precomp (upd y true) ma = fun z => !precomp (upd y true) Ma z := by
      funext z
      exact compl z
    rw [e, norm_not]
  have h2 : N (Ga.image (precomp (upd y true))) + 2 ≤ N Ga :=
    merge_step hGaSL y true (Finset.mem_image_of_mem _ hMG) (Finset.mem_image_of_mem _ hmnG)
      hMaT hmaT (dep_not_indep hMay) (dep_not_indep hmay) hne hmerge
  -- the tagged family
  have e3 : G.image (precomp (tagIn tau2)) =
      (Ga.image (precomp (upd y true))).image (precomp (tagIn tau2)) := by
    rw [hGa, Finset.image_image, Finset.image_image]
    congr 1
    funext f z
    have e1 : upd y true (tagIn tau2 z) = tagIn tau2 z :=
      upd_eq_self (by rw [hy, hlst, tagIn_tag]; simp [tau2])
    have e2 : upd x false (tagIn tau2 z) = tagIn tau2 z :=
      upd_eq_self (by rw [hx, hlst, tagIn_tag]; simp [tau2])
    change f (tagIn tau2 z) = f (upd x false (upd y true (tagIn tau2 z)))
    rw [e1, e2]
  have h3 := N_cmp_le (tagIn tau2) (tagIn_atom tau2) (Ga.image (precomp (upd y true)))
  rw [← e3] at h3
  have hG2 : SL (G.image (precomp (tagIn tau2))) := sl_cmp _ (tagIn_atom tau2) hG
  -- the checker function
  set o : BF (2 * (w + 1)) := precomp (tagIn tau2) M with ho
  have hchk : ∀ z, o z = true ↔ SortedKeys z := by
    intro z
    rw [← tag_check hF tau2 tau2_mono z]
    constructor
    · intro h i c hτ
      have hi : i = 1 := by simpa [tau2] using hτ
      have hc0 : c = 0 := Subsingleton.elim _ _
      rw [hi, hc0]; exact h
    · intro h
      exact h 1 0 (by simp [tau2])
  have hconst : ∀ b : Bool, SortedKeys (fun _ : Fin (2 * (w + 1)) => b) := fun b i j _ => le_rfl
  have hbad : ¬SortedKeys (fun p : Fin (2 * (w + 1)) => decide (p = pos 0 0)) := by
    intro h
    have h1 := h 0 1 (by decide)
    have h2 := val_key_lt (z := fun p : Fin (2 * (w + 1)) => decide (p = pos 0 0)) (i := 1) (i' := 0)
      (by simp [pos_eq_iff]) (by simp)
    omega
  have hoT : ¬Triv o := by
    rintro (⟨b, hb⟩ | ⟨q, b, hb⟩)
    · have h1 := (hchk _).2 (hconst false)
      have h2 := hbad
      rw [← hchk, hb] at h2
      rw [hb] at h1
      exact h2 h1
    · have h1 := (hchk _).2 (hconst false)
      have h2 := hbad
      have h3 := (hchk _).2 (hconst true)
      rw [← hchk] at h2
      rw [hb] at h1 h2 h3
      cases b <;> simp at h1 h2 h3
  have hoG : o ∈ G.image (precomp (tagIn tau2)) := Finset.mem_image_of_mem _ hMG
  obtain ⟨K, hK, hKe⟩ := circuit_of_sl hG2 hoG hoT
  refine ⟨K, fun z => ?_, ?_⟩
  · rw [hKe, hchk]
  · have := N_le_card G
    omega

/-! ## Binary tags: `t ≥ log₂ n` extra bits -/

/-- The `t`-bit binary expansion of `i`, most significant bit first. -/
def binTag (t i : ℕ) : Fin t → Bool := fun c => i.testBit (t - 1 - c)

theorem val_binTag : ∀ (t i : ℕ), val (binTag t i) = i % 2 ^ t
  | 0, i => by simp [val, Nat.mod_one]
  | t + 1, i => by
    have e1 : val (binTag (t + 1) i) = 2 * val (fun j : Fin t => binTag (t + 1) i j.castSucc) +
        (binTag (t + 1) i (Fin.last t)).toNat := rfl
    have e2 : (fun j : Fin t => binTag (t + 1) i j.castSucc) = binTag t (i / 2) := by
      funext j
      have hj := j.isLt
      have e : t + 1 - 1 - (j.castSucc : ℕ) = (t - 1 - (j : ℕ)) + 1 := by
        simp only [Fin.val_castSucc]; omega
      simp only [binTag, e, Nat.testBit_succ]
    have e3 : (binTag (t + 1) i (Fin.last t)).toNat = i % 2 := by
      have e : t + 1 - 1 - ((Fin.last t : Fin (t + 1)) : ℕ) = 0 := by simp
      simp only [binTag, e, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
    rw [e1, e2, e3, val_binTag t (i / 2), pow_succ', Nat.mod_mul]
    omega

/-- **Sorter with `t ≥ log₂ n` extra bits ⟶ checker, `t + 1` gates smaller** (`n ≥ 3`).
Binary position tags; the tag of position `0` is all zeros, so at most `n * t - t` tag bits are
`1`. (The true count is about `n * t / 2`, which would give a gain of about `n * t / 2`;
`checker_of_tagged_sorter` gives that once the `1` bits are counted.) -/
theorem checker_of_sorter_log {n w t : ℕ} (hn : 3 ≤ n) (hw : 1 ≤ w) (hnt : n ≤ 2 ^ t)
    (S : Circuit (fullSignature 2 Bool) (n * (w + t)) (n * (w + t))) (hS : Sorts B2 S) :
    ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K ∧
      K.size + t + 1 ≤ S.size := by
  set τ : Fin n → Fin t → Bool := fun i => binTag t i with hτdef
  have hval : ∀ i : Fin n, val (τ i) = i := fun i => by
    rw [hτdef, val_binTag, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hnt)]
  have hτ : ∀ i j : Fin n, i < j → val (τ i) < val (τ j) := fun i j h => by
    rw [hval, hval]; exact h
  have hone : ∀ i : Fin n, 0 < i.val → ∃ c, τ i c = true := by
    intro i hi
    by_contra hno
    have : val (τ i) = 0 := val_eq_zero fun c => by
      cases h : τ i c
      · rfl
      · exact absurd ⟨c, h⟩ hno
    rw [hval] at this
    omega
  -- at least two ones
  obtain ⟨c1, hc1⟩ := hone ⟨1, by omega⟩ (by simp)
  obtain ⟨c2, hc2⟩ := hone ⟨2, by omega⟩ (by simp)
  have hO : 2 ≤ ones τ := by
    have hsub : ({((⟨1, by omega⟩ : Fin n), c1), ((⟨2, by omega⟩ : Fin n), c2)} :
        Finset (Fin n × Fin t)) ⊆ Finset.univ.filter fun ic => τ ic.1 ic.2 = true := by
      intro ic hic
      simp only [Finset.mem_insert, Finset.mem_singleton] at hic
      rcases hic with rfl | rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc1⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc2⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair (by simp [Prod.ext_iff, Fin.ext_iff])] at this
  -- at most `n * t - t` ones
  have hU : ones τ + t ≤ n * t := by
    have hzero : ∀ c, τ ⟨0, by omega⟩ c = false := by
      intro c; simp [hτdef, binTag]
    have hdisj : Disjoint (Finset.univ.filter fun ic : Fin n × Fin t => τ ic.1 ic.2 = true)
        (Finset.univ.image fun c : Fin t => ((⟨0, by omega⟩ : Fin n), c)) := by
      rw [Finset.disjoint_left]
      intro ic h1 h2
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h2
      have := (Finset.mem_filter.1 h1).2
      rw [hzero] at this; cases this
    have h1 := Finset.card_le_card (Finset.subset_univ
      ((Finset.univ.filter fun ic : Fin n × Fin t => τ ic.1 ic.2 = true) ∪
        (Finset.univ.image fun c : Fin t => ((⟨0, by omega⟩ : Fin n), c))))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
      (fun a b h => (Prod.ext_iff.1 h).2)] at h1
    simpa [ones] using h1
  obtain ⟨K, hK, hs⟩ := checker_of_tagged_sorter (by omega) hw τ hτ hO S hS
  exact ⟨K, hK, by omega⟩

/-! ## The relative conjecture -/

/-- **Conjecture (low level of a sorter, relative form).** Every sorter of `n` keys of `w + 1`
bits is at least `4 * (n - 1) + 1` gates bigger than some checker of `n` keys of `w` bits.
OPEN. This is a `Prop`-valued definition, not an assumption of any theorem above.

Evidence. `n = 2`: true (compare `many_key_lower_bound` with `exists_checker_B2`); the relative
proof `checker_of_sorter_two` reaches `3` of the required `5`. Exact data: `SORT(2,2) = 9`,
`CHECK(2,1) = 1`. For general `n` the relative technique of this file proves a version with
`⌈log₂ n⌉` extra bits and gain `⌈log₂ n⌉ + 1` (`checker_of_sorter_log`).
Reason to believe it: the low level of a sorter has `2 * n` outputs' worth of work
(`layer` in `ManyKey.lean` proves `2 * n` classes die when a level is removed), and what remains
still sorts, which is more than checking. -/
def LowLevel (n : ℕ) : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Circuit (fullSignature 2 Bool) (n * (w + 1)) (n * (w + 1)), Sorts B2 S →
    ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K ∧
      K.size + 4 * (n - 1) + 1 ≤ S.size

/-- **Conjecture (one more bit costs a checker at most `4 * (n - 1)` gates).** OPEN.
True for the ripple checker of `Checker.lean` (it is how that checker is built); the content of
the conjecture is that it holds starting from an arbitrary (e.g. minimum) checker. Exact data:
`CHECK(2,k) = 1, 5, 9`, `CHECK(3,1) = 3`, `CHECK(3,2) ≤ 10`. -/
def CheckStep (n : ℕ) : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K →
    ∃ K' : Circuit (fullSignature 2 Bool) (n * (w + 1)) 1, ChecksSorted B2 K' ∧
      K'.size ≤ K.size + 4 * (n - 1)

/-- `LowLevel 2` holds, but only by comparing absolute bounds (`4w + 2` against `4w - 3`). -/
theorem lowLevel_two : LowLevel 2 := by
  intro w hw S hS
  obtain ⟨K, hK, hs⟩ := exists_checker_B2 (n := 2) (w := w) le_rfl hw
  have := many_key_lower_bound 2 (w + 1) le_rfl (by omega) S hS
  exact ⟨K, hK, by omega⟩

/-- The two relative conjectures give the separation for every `w`: no absolute lower bound
is used beyond the proved one-bit case. -/
theorem strictSeparation_of_relative {n : ℕ} (hn : 2 ≤ n) (hL : LowLevel n) (hC : CheckStep n)
    (w : ℕ) (hw : 1 ≤ w) : StrictSeparation n w := by
  rcases Nat.lt_or_ge w 2 with h1 | h2
  · obtain rfl : w = 1 := by omega
    exact strictSeparation_one_bit hn
  · obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    have hv : 1 ≤ v := by omega
    obtain ⟨K₀, hK₀, -⟩ := exists_checker_B2 (n := n) (w := v) hn hv
    have hex : ∃ m, ∃ K : Circuit (fullSignature 2 Bool) (n * v) 1, ChecksSorted B2 K ∧ K.size = m :=
      ⟨_, K₀, hK₀, rfl⟩
    obtain ⟨K, hK, hKm⟩ := Nat.find_spec hex
    have hmin : ∀ K' : Circuit (fullSignature 2 Bool) (n * v) 1, ChecksSorted B2 K' →
        K.size ≤ K'.size := fun K' hK' => hKm ▸ Nat.find_min' hex ⟨K', hK', rfl⟩
    obtain ⟨K', hK', hs'⟩ := hC v hv K hK
    refine ⟨K', hK', fun S hS => ?_⟩
    obtain ⟨K₁, hK₁, hs₁⟩ := hL v hv S hS
    have := hmin K₁ hK₁
    omega

#print axioms checker_of_tagged_sorter
#print axioms checker_of_sorter_two
#print axioms checker_of_sorter_log
#print axioms strictSeparation_of_relative
#print axioms lowLevel_two
#print axioms realize

end SortVsCheck
