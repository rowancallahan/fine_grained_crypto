
open scoped Classical

/-! ### From straight-line families to good lists -/

noncomputable def classSet {n : Nat} (S : Finset (BF n)) : Finset (BF n) :=
  (S.image norm).filter (fun f => ¬Triv f)

theorem N_eq_card {n : Nat} (S : Finset (BF n)) : N S = (classSet S).card := rfl

theorem norm_zero_false {n : Nat} (f : BF n) : norm f (fun _ => false) = false := by
  unfold norm
  by_cases h : f (fun _ => false) = true
  · simp [h]
  · simp at h; simp [h]

theorem norm_eq_self_of {n : Nat} {g : BF n} (h : g (fun _ => false) = false) : norm g = g := by
  unfold norm; simp [h]

theorem norm_norm {n : Nat} (f : BF n) : norm (norm f) = norm f :=
  norm_eq_self_of (norm_zero_false f)

theorem mem_classSet {n : Nat} {S : Finset (BF n)} {c : BF n} :
    c ∈ classSet S ↔ ∃ f ∈ S, norm f = c ∧ ¬Triv c := by
  unfold classSet
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hT⟩; exact ⟨f, hf, rfl, hT⟩
  · rintro ⟨f, hf, rfl, hT⟩; exact ⟨⟨f, hf, rfl⟩, hT⟩

theorem norm_of_mem_classSet {n : Nat} {S : Finset (BF n)} {c : BF n} (h : c ∈ classSet S) :
    norm c = c := by
  obtain ⟨f, _, rfl, _⟩ := mem_classSet.1 h
  exact norm_norm f

theorem classSet_insert {n : Nat} (S : Finset (BF n)) (w : BF n) :
    classSet (insert w S) = if Triv w then classSet S else insert (norm w) (classSet S) := by
  unfold classSet
  rw [Finset.image_insert, Finset.filter_insert]
  by_cases h : Triv w
  · have : Triv (norm w) := triv_norm.2 h
    simp [this, h]
  · have : ¬Triv (norm w) := fun h' => h (triv_norm.1 h')
    simp [this, h]

theorem norm_xorb {n : Nat} (s : Bool) (B : BF n) : norm (fun z => xor s (B z)) = norm B := by
  cases s
  · have : (fun z => xor false (B z)) = B := by funext z; simp
    rw [this]
  · have : (fun z => xor true (B z)) = fun z => !B z := by funext z; simp
    rw [this, norm_not]

theorem triv_xorb {n : Nat} (s : Bool) {B : BF n} (h : Triv B) : Triv (fun z => xor s (B z)) :=
  triv_norm.1 (by rw [norm_xorb]; exact triv_norm.2 h)

theorem wire_cases {n : Nat} {V : List Nat} (cfg : TabCfg n V) {S : Finset (BF n)} {T : List Nat}
    (hc1 : ∀ c ∈ classSet S, ∃ x ∈ T, Rep c x) {u : BF n} (hu : IsWire S u) :
    (∃ b, u = fun _ => b) ∨ ∃ (B : BF n) (s : Bool) (b : Nat), u = (fun z => xor s (B z)) ∧
      Rep B b ∧ b ∈ V ++ T ∧ (Triv B ∨ B ∈ classSet S) := by
  by_cases hT : Triv u
  · rcases hT with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
    · exact Or.inl ⟨b, rfl⟩
    · obtain ⟨v, hv, hr⟩ := cfg.vall i
      exact Or.inr ⟨fun z => z i, b, v, rfl, hr, List.mem_append.2 (Or.inl hv),
        Or.inl (Or.inr ⟨i, false, by funext z; simp⟩)⟩
  · have hmem : u ∈ S := hu.resolve_left fun h => hT (atom_triv h)
    have hc : norm u ∈ classSet S :=
      mem_classSet.2 ⟨u, hmem, rfl, fun h => hT (triv_norm.1 h)⟩
    obtain ⟨x, hx, hr⟩ := hc1 _ hc
    rcases norm_cases u with h | h
    · exact Or.inr ⟨norm u, false, x, by funext z; rw [h]; simp, hr,
        List.mem_append.2 (Or.inr hx), Or.inr hc⟩
    · exact Or.inr ⟨norm u, true, x, by funext z; have := congrFun h z; rw [this]; simp, hr,
        List.mem_append.2 (Or.inr hx), Or.inr hc⟩

theorem gen_and {M : Nat} (b1 b2 : Nat) (e1 e2 : Bool) :
    nrm M ((b1 ^^^ (bif e1 then M else 0)) &&& (b2 ^^^ (bif e2 then M else 0))) ∈ gen M b1 b2 := by
  cases e1 <;> cases e2 <;> simp [gen]

theorem new_table {n : Nat} {V : List Nat} (cfg : TabCfg n V) {S : Finset (BF n)} {T : List Nat}
    (hc1 : ∀ c ∈ classSet S, ∃ x ∈ T, Rep c x) (hc2 : ∀ x ∈ T, ∃ c ∈ classSet S, Rep c x)
    (op : Bool → Bool → Bool) {u v : BF n} (hu : IsWire S u) (hv : IsWire S v)
    (hT : ¬Triv (fun z => op (u z) (v z))) (hnew : norm (fun z => op (u z) (v z)) ∉ classSet S) :
    ∃ x, Rep (norm (fun z => op (u z) (v z))) x ∧ Cand (MM n) V T x := by
  set w : BF n := fun z => op (u z) (v z) with hw
  -- a nontrivial class not already present
  have key : ∀ (g : BF n) (b : Nat), norm g = norm w → Rep g b →
      Rep (norm w) (nrm (MM n) b) ∧ nrm (MM n) b ≠ 0 ∧ nrm (MM n) b ∉ V ∧ nrm (MM n) b ∉ T := by
    intro g b hg hr
    have hn : Rep (norm w) (nrm (MM n) b) := by rw [← hg]; exact rep_norm hr
    have hgT : ¬Triv g := fun h => hT (triv_norm.1 (hg ▸ triv_norm.2 h))
    have := (triv_iff cfg hr).not.1 hgT
    simp only [Bool.or_eq_true, not_or, memN_iff, Nat.beq_eq] at this
    refine ⟨hn, this.1, this.2, fun hx => ?_⟩
    obtain ⟨c, hc, hrc⟩ := hc2 _ hx
    have := rep_inj cfg.surj hrc hn
    exact hnew (this ▸ hc)
  have notnew : ∀ B : BF n, (Triv B ∨ B ∈ classSet S) → ∀ s : Bool,
      norm w = norm (fun z => xor s (B z)) → False := by
    intro B hB s h
    rw [norm_xorb] at h
    rcases hB with hB | hB
    · exact hT (triv_norm.1 (h ▸ triv_norm.2 hB))
    · apply hnew
      rw [h, norm_of_mem_classSet hB]
      exact hB
  have constcase : ∀ (φ : Bool → Bool) (y : BF n), IsWire S y → w = (fun z => φ (y z)) → False := by
    intro φ y hy hwy
    rcases comp_bool φ y with ⟨b, hb⟩ | hn
    · exact hT (Or.inl ⟨b, by rw [hwy]; exact hb⟩)
    · have hn' : norm w = norm y := by rw [hwy]; exact hn
      by_cases hyT : Triv y
      · exact hT ((triv_congr hn').2 hyT)
      · have hym : y ∈ S := hy.resolve_left fun h => hyT (atom_triv h)
        exact hnew (hn' ▸ mem_classSet.2 ⟨y, hym, rfl, fun h => hyT (triv_norm.1 h)⟩)
  rcases wire_cases cfg hc1 hu with ⟨b, rfl⟩ | ⟨B1, s1, b1, rfl, hr1, hm1, hB1⟩
  · exact (constcase (op b) v hv rfl).elim
  rcases wire_cases cfg hc1 hv with ⟨b, rfl⟩ | ⟨B2, s2, b2, rfl, hr2, hm2, hB2⟩
  · exact (constcase (fun a => op a b) _ hu rfl).elim
  have hwG : w = fun z => (fun p q => op (xor s1 p) (xor s2 q)) (B1 z) (B2 z) := rfl
  rcases rep_op_cases (fun p q => op (xor s1 p) (xor s2 q)) with
    ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, e1, e2, hs⟩ | ⟨s, hs⟩
  · exact (hT (Or.inl ⟨s, by funext z; exact hs _ _⟩)).elim
  · exact (notnew B1 hB1 s (by congr 1; funext z; exact hs _ _)).elim
  · exact (notnew B2 hB2 s (by congr 1; funext z; exact hs _ _)).elim
  · set g : BF n := fun z => (xor e1 (B1 z)) && (xor e2 (B2 z)) with hg
    have hwg : w = fun z => xor s (g z) := by funext z; exact hs _ _
    have hr : Rep g ((b1 ^^^ (bif e1 then MM n else 0)) &&& (b2 ^^^ (bif e2 then MM n else 0))) :=
      rep_and (rep_xorM e1 hr1) (rep_xorM e2 hr2)
    obtain ⟨hn, h0, hV, hTn⟩ := key g _ (by rw [hwg, norm_xorb]) hr
    exact ⟨_, hn, h0, hV, hTn, b1, hm1, b2, hm2, gen_and b1 b2 e1 e2⟩
  · set g : BF n := fun z => xor (B1 z) (B2 z) with hg
    have hwg : w = fun z => xor s (g z) := by funext z; exact hs _ _
    have hr : Rep g (b1 ^^^ b2) := rep_xor hr1 hr2
    obtain ⟨hn, h0, hV, hTn⟩ := key g _ (by rw [hwg, norm_xorb]) hr
    refine ⟨_, hn, h0, hV, hTn, b1, hm1, b2, hm2, ?_⟩
    simp [gen]

theorem sl_good {n : Nat} {V : List Nat} (cfg : TabCfg n V) :
    ∀ S : Finset (BF n), SL S → ∃ T : List Nat, GoodT (MM n) V T ∧ T.length = N S ∧
      (∀ c ∈ classSet S, ∃ x ∈ T, Rep c x) ∧ (∀ x ∈ T, ∃ c ∈ classSet S, Rep c x) := by
  intro S hS
  induction hS with
  | empty =>
    refine ⟨[], GoodT.nil, ?_, fun c hc => by simp [classSet] at hc, by simp⟩
    simp [N_eq_card, classSet]
  | @step S op u v hS hu hv ih =>
    obtain ⟨T, hT, hlen, hc1, hc2⟩ := ih
    set w : BF n := fun x => op (u x) (v x) with hw
    by_cases hTw : Triv w
    · refine ⟨T, hT, ?_, ?_, ?_⟩
      · rw [N_eq_card, classSet_insert, if_pos hTw]; exact hlen
      · intro c hc
        rw [classSet_insert, if_pos hTw] at hc
        exact hc1 c hc
      · intro x hx
        obtain ⟨c, hc, hr⟩ := hc2 x hx
        refine ⟨c, ?_, hr⟩
        rw [classSet_insert, if_pos hTw]; exact hc
    · by_cases hin : norm w ∈ classSet S
      · have e : classSet (insert w S) = classSet S := by
          rw [classSet_insert, if_neg hTw]; exact Finset.insert_eq_of_mem hin
        refine ⟨T, hT, ?_, ?_, ?_⟩
        · rw [N_eq_card, e]; exact hlen
        · intro c hc; rw [e] at hc; exact hc1 c hc
        · intro x hx
          obtain ⟨c, hc, hr⟩ := hc2 x hx
          exact ⟨c, by rw [e]; exact hc, hr⟩
      · obtain ⟨x, hxr, hxc⟩ := new_table cfg hc1 hc2 op hu hv hTw hin
        have e : classSet (insert w S) = insert (norm w) (classSet S) := by
          rw [classSet_insert, if_neg hTw]
        refine ⟨x :: T, GoodT.cons hT hxc, ?_, ?_, ?_⟩
        · rw [N_eq_card, e, Finset.card_insert_of_notMem hin]
          simp [hlen, N_eq_card]
        · intro c hc
          rw [e] at hc
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact ⟨x, List.mem_cons_self, hxr⟩
          · obtain ⟨y, hy, hr⟩ := hc1 c hc
            exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨norm w, by rw [e]; exact Finset.mem_insert_self _ _, hxr⟩
          · obtain ⟨c, hc, hr⟩ := hc2 y hy
            exact ⟨c, by rw [e]; exact Finset.mem_insert_of_mem hc, hr⟩

end Chain27
end SortVsCheck
