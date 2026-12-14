module

public import SortVsCheck.CheckToSort
public import SortVsCheck.CheckerExact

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

#print axioms checker_of_tagged_sorter

end SortVsCheck
