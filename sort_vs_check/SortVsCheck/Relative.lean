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

end SortVsCheck
