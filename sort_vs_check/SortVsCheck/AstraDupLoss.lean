module

public import SortVsCheck.AstraDup
public import SortVsCheck.IsolationOne

@[expose] public section
namespace SortVsCheck
open scoped Classical
variable {w : ℕ} {S : Finset (BF (3 * (w+2)))}
  {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}

/-- Classes becoming trivial under duplication, counted up to complement. -/
noncomputable def dupDeaths (S : Finset (BF (3 * (w+2)))) :=
  (S.filter fun f => ¬Triv f ∧ Triv (precomp (dupLead 3 w) f)).image norm

private theorem dupLead_certificate (hF : IsSort F) (hW : ∀ p, IsWire S (fun z => F z p)) :
    let e := dupLead 3 w
    let K := Finset.univ.image (fun i : Fin 3 => norm (isoPsi F (.inl i)))
    let D := dupDeaths S ∪ K
    (dupDeaths S).card + 3 = D.card ∧
    (∀ f, norm f ∈ dupDeaths S → Triv (precomp e f)) ∧
    (∀ k ∈ D, ∃ f ∈ S, ¬Triv f ∧ norm f = k) ∧
    (∀ f ∈ S, norm f ∈ D → Triv (precomp e f) ∨
      ∃ h ∈ S, ¬Triv h ∧ norm h ∉ D ∧ norm (precomp e h) = norm (precomp e f)) := by
  let a (i : Fin 3) := isoPsi F (.inl i)
  let b (i : Fin 3) := fun z => F z (pos i (0 : Fin (w+1)).succ)
  let e := dupLead 3 w
  let K := Finset.univ.image (fun i => norm (a i))
  have na (i) : norm (a i) = a i := by simp [norm,a,isoPsi_zero hF]
  have card : K.card = 3 := by
    have inj : Function.Injective (fun i => norm (a i)) := by
      intro i j h
      change norm (a i) = norm (a j) at h
      rw [na,na] at h
      exact Sum.inl.inj (isoPsi_inj hF h)
    exact (Finset.card_image_of_injective _ inj).trans (by simp)
  have ta (i) : ¬Triv (a i) := isoPsi_nontriv (by decide) hF (.inl i)
  have eq (i) : precomp e (a i) = precomp e (b i) := hF.dupLead_rank i
  have tb (i) : ¬Triv (precomp e (b i)) := by
    have h : precomp e (b i) = isoPsi (dupSort F) (.inl i) := by
      funext z
      simp only [isoPsi,dupSort,ofKeys_pos,precomp,e,b]
    rw [h]
    exact isoPsi_nontriv (by decide) hF.dupSort _
  have dead (f) (hf : norm f ∈ dupDeaths S) : Triv (precomp e f) := by
    obtain ⟨g,hg,h⟩ := Finset.mem_image.mp hf
    exact (triv_congr (cmp_congr e h)).mp (Finset.mem_filter.mp hg).2.2
  have dis : Disjoint (dupDeaths S) K := by
    apply Finset.disjoint_left.mpr
    intro k hd hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact tb i (eq i ▸ dead _ hd)
  have sep (i) : norm (b i) ∉ K := by
    intro hi
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp hi
    have z : precomp (emb0n 3 (w+1)) (a j) = fun _ => false := by
      funext x
      exact (hF.top _ j).mpr (by simp)
    have y : precomp (emb0n 3 (w+1)) (b i) = isoPsi (lowSort F) (.inl i) := by
      funext x
      simp only [isoPsi,lowSort,ofKeys_pos,precomp,b]
    have he := cmp_congr (emb0n 3 (w+1)) h
    rw [z,y] at he
    exact isoPsi_nontriv (by decide) hF.lowSort _ ((triv_congr he).mp (Or.inl ⟨false,rfl⟩))
  have hc : (dupDeaths S).card + 3 = (dupDeaths S ∪ K).card := by rw [Finset.card_union_of_disjoint dis,card]
  have present : ∀ k ∈ dupDeaths S ∪ K, ∃ f ∈ S, ¬Triv f ∧ norm f = k := by
    intro k hk
    rcases Finset.mem_union.mp hk with hd | ha
    · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hd
      exact ⟨g,(Finset.mem_filter.mp hg).1,(Finset.mem_filter.mp hg).2.1,rfl⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨a i,(hW (pos i 0)).resolve_left (fun h => ta i (atom_triv h)),ta i,rfl⟩
  have killed : ∀ f ∈ S, norm f ∈ dupDeaths S ∪ K → Triv (precomp e f) ∨
      ∃ h ∈ S, ¬Triv h ∧ norm h ∉ dupDeaths S ∪ K ∧ norm (precomp e h) = norm (precomp e f) := by
    intro f _ hf
    rcases Finset.mem_union.mp hf with hd | ha
    · exact Or.inl (dead f hd)
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp ha
    have nt : ¬Triv (b i) := fun ht => tb i (triv_cmp e (dupLead_atom 3 w) ht)
    refine Or.inr ⟨b i,(hW _).resolve_left (fun hh => nt (atom_triv hh)),nt,?_,?_⟩
    · exact fun hm => (Finset.mem_union.mp hm).elim (fun d => tb i (dead _ d)) (sep i)
    · rw [← eq]; exact cmp_congr e h
  exact ⟨hc,dead,present,killed⟩

/-- Outside the three leading ranks, surviving classes cannot merge at equality. -/
theorem dupLead_rank_loss_rigid (hF : IsSort F) (hW : ∀ p, IsWire S (fun z => F z p)) :
    N (S.image (precomp (dupLead 3 w))) + (dupDeaths S).card + 3 ≤ N S ∧
    (N (S.image (precomp (dupLead 3 w))) + (dupDeaths S).card + 3 = N S →
      ∀ u ∈ S, ¬Triv (precomp (dupLead 3 w) u) →
        (∀ i : Fin 3, norm u ≠ norm (isoPsi F (.inl i))) →
      ∀ v ∈ S, ¬Triv (precomp (dupLead 3 w) v) →
        (∀ i : Fin 3, norm v ≠ norm (isoPsi F (.inl i))) →
        norm (precomp (dupLead 3 w) v) = norm (precomp (dupLead 3 w) u) → norm v = norm u) := by
  let a (i : Fin 3) := isoPsi F (.inl i)
  let e := dupLead 3 w
  let K := Finset.univ.image (fun i => norm (a i))
  obtain ⟨hc,dead,present,killed⟩ := dupLead_certificate hF hW
  constructor
  · rw [Nat.add_assoc,hc]
    exact drop_set e (dupLead_atom 3 w) _ present killed
  intro heq u hu htu hnu v hv htv hnv he
  rw [Nat.add_assoc,hc] at heq
  have outside (f) (ht : ¬Triv (precomp e f)) (hne : ∀ i, norm f ≠ norm (a i)) :
      norm f ∉ dupDeaths S ∪ K := by
    intro mem
    rcases Finset.mem_union.mp mem with hd | hk
    · exact ht (dead f hd)
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hk
    exact hne i hi.symm
  exact (drop_set_tight e (dupLead_atom 3 w) _ present killed heq hu
    (fun h => htu (triv_cmp e (dupLead_atom 3 w) h)) (outside u htu hnu)).2 v hv
    (fun h => htv (triv_cmp e (dupLead_atom 3 w) h)) (outside v htv hnv) he

theorem dupLead_rank_loss (hF : IsSort F) (hW : ∀ p, IsWire S (fun z => F z p)) :
    N (S.image (precomp (dupLead 3 w))) + (dupDeaths S).card + 3 ≤ N S := by
  exact (dupLead_rank_loss_rigid hF hW).1

theorem ExactMaskP.dupDeaths_le_four (h : ExactMaskP w S) (hF : IsSort F)
    (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) : (dupDeaths S).card ≤ 4 := by
  have := h.dupLead_loss hF hS hW
  have := dupLead_rank_loss hF hW
  omega

/-- An additional collision costs one of the four possible trivializations. -/
theorem ExactMaskP.dupDeaths_le_three_of_collision (h : ExactMaskP w S) (hF : IsSort F)
    (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) {u v : BF (3 * (w+2))}
    (hu : u ∈ S) (hv : v ∈ S) (htu : ¬Triv (precomp (dupLead 3 w) u))
    (hnu : ∀ i : Fin 3, norm u ≠ norm (isoPsi F (.inl i)))
    (hnv : ∀ i : Fin 3, norm v ≠ norm (isoPsi F (.inl i)))
    (hne : norm v ≠ norm u)
    (he : norm (precomp (dupLead 3 w) v) = norm (precomp (dupLead 3 w) u)) :
    (dupDeaths S).card ≤ 3 := by
  have hle := h.dupLead_loss hF hS hW
  obtain ⟨hl,hr⟩ := dupLead_rank_loss_rigid hF hW
  by_contra hx
  exact hne (hr (by omega) u hu htu hnu v hv (fun ht => htu ((triv_congr he).mp ht)) hnv he)

/-- Any collection of surviving non-leading wires shares the same four units
of loss with all trivialized classes. Count images once even for many-way mergers. -/
theorem ExactMaskP.dup_collision_budget (h : ExactMaskP w S) (hF : IsSort F)
    (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (T : Finset (BF (3 * (w+2)))) (hT : T ⊆ S)
    (ht : ∀ f ∈ T, ¬Triv (precomp (dupLead 3 w) f))
    (hn : ∀ f ∈ T, ∀ i : Fin 3, norm f ≠ norm (isoPsi F (.inl i))) :
    (dupDeaths S).card + (T.image norm).card ≤
      4 + ((T.image (precomp (dupLead 3 w))).image norm).card := by
  let e := dupLead 3 w
  let K := Finset.univ.image (fun i : Fin 3 => norm (isoPsi F (.inl i)))
  let D := dupDeaths S ∪ K
  let A := (S.image norm).filter (fun f => ¬Triv f)
  let B := ((S.image (precomp e)).image norm).filter (fun f => ¬Triv f)
  let U := T.image norm
  let V := (T.image (precomp e)).image norm
  let r := fun f => norm (precomp e f)
  obtain ⟨hc,dead,present,killed⟩ := dupLead_certificate hF hW
  have memA (f) (hf : f ∈ S) (nt : ¬Triv f) : norm f ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hf, fun t => nt (triv_norm.mp t)⟩
  have da : D ⊆ A := by
    intro k hk
    obtain ⟨f,hf,nt,rfl⟩ := present k hk
    exact memA f hf nt
  have ua : U ⊆ A \ D := by
    intro k hk
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_sdiff.mpr ⟨memA f (hT hf) (fun t => ht f hf (triv_cmp e (dupLead_atom 3 w) t)),?_⟩
    intro hd
    rcases Finset.mem_union.mp hd with d | d
    · exact ht f hf (dead f d)
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp d
    exact hn f hf i hi.symm
  have cover (f) (hf : f ∈ S) (nt : ¬Triv f) (out : norm f ∉ D) :
      r f ∈ ((A \ D) \ U).image r ∪ V := by
    by_cases hu : norm f ∈ U
    · obtain ⟨g,hg,he⟩ := Finset.mem_image.mp hu
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_,Finset.mem_image_of_mem (precomp e) hg,cmp_congr e he⟩)
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨norm f,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨memA f hf nt,out⟩,hu⟩,norm_cmp_norm e f⟩)
  have sub : B ⊆ ((A \ D) \ U).image r ∪ V := by
    intro z hz
    simp only [B, Finset.mem_filter, Finset.mem_image] at hz
    obtain ⟨⟨_,⟨f,hf,rfl⟩,rfl⟩,nt⟩ := hz
    by_cases hd : norm f ∈ D
    · rcases killed f hf hd with t | ⟨g,hg,t,out,he⟩
      · exact False.elim (nt (triv_norm.mpr t))
      rw [← he]
      exact cover g hg t out
    exact cover f hf (fun t => nt (triv_norm.mpr (triv_cmp e (dupLead_atom 3 w) t))) hd
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have img : (((A \ D) \ U).image r).card ≤ ((A \ D) \ U).card := Finset.card_image_le
  have c1 := Finset.card_sdiff_add_card_eq_card da
  have c2 := Finset.card_sdiff_add_card_eq_card ua
  have loss : A.card ≤ B.card + 7 := h.dupLead_loss hF hS hW
  change (dupDeaths S).card + 3 = D.card at hc
  change (dupDeaths S).card + U.card ≤ 4 + V.card
  omega

/-- After duplication, a surviving selected class must reduce to a unary
function of an unselected wire or of a strictly earlier selected class.
Ranks are assigned to normalized classes to exclude cycles up to complement. -/
theorem ExactMaskP.dup_unary_chains (h : ExactMaskP w S) (hF : IsSort F)
    (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (C : Finset (BF (3 * (w+2)))) (sub : C ⊆ S)
    (fresh : ∀ u ∈ C, ¬Triv u ∧ ∀ i : Fin 3, norm u ≠ norm (isoPsi F (.inl i)))
    (rank : BF (3 * (w+2)) → ℕ)
    (step : ∀ u ∈ C, ¬Triv (precomp (dupLead 3 w) u) →
      ∃ v, IsWire S v ∧ (∀ i : Fin 3, norm v ≠ norm (isoPsi F (.inl i))) ∧
        (norm v ∈ C.image norm → rank (norm v) < rank (norm u)) ∧
        ∃ φ : Bool → Bool, precomp (dupLead 3 w) u = fun z => φ (precomp (dupLead 3 w) v z)) :
    (dupDeaths S ∪ C.image norm).card ≤ 4 := by
  let e := dupLead 3 w
  let K := Finset.univ.image (fun i : Fin 3 => norm (isoPsi F (.inl i)))
  let D := dupDeaths S ∪ K
  let L := D ∪ C.image norm
  obtain ⟨hc,dead,present,killed⟩ := dupLead_certificate hF hW
  have outside (v) (hn : ∀ i : Fin 3, norm v ≠ norm (isoPsi F (.inl i))) : norm v ∉ K := by
    intro hv
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
    exact hn i hi.symm
  have child (f) (hf : norm f ∈ C.image norm) (nt : ¬Triv (precomp e f)) :
      ∃ v ∈ S, ¬Triv v ∧ norm v ∉ L ∧ norm (precomp e v) = norm (precomp e f) := by
    induction r : rank (norm f) using Nat.strong_induction_on generalizing f with
    | ind a ih =>
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hf
      have eq := cmp_congr e he
      obtain ⟨v,hv,hn,prior,φ,ev⟩ := step u hu (fun t => nt ((triv_congr eq).mp t))
      rw [ev] at eq
      rcases comp_bool φ (precomp e v) with ⟨c,t⟩ | t
      · exact (nt ((triv_congr eq).mp (Or.inl ⟨c,t⟩))).elim
      have ve := t.symm.trans eq
      have nv : ¬Triv (precomp e v) := fun a => nt ((triv_congr ve).mp a)
      have orig : ¬Triv v := fun a => nv (triv_cmp e (dupLead_atom 3 w) a)
      by_cases inside : norm v ∈ C.image norm
      · have lt := prior inside
        rw [he,r] at lt
        obtain ⟨w',hw,tw,ow,ew⟩ := ih _ lt v inside nv rfl
        exact ⟨w',hw,tw,ow,ew.trans ve⟩
      refine ⟨v,hv.resolve_left (fun a => orig (atom_triv a)),orig,?_,ve⟩
      intro mem
      rcases Finset.mem_union.mp mem with d | c
      · exact (Finset.mem_union.mp d).elim (fun a => nv (dead v a)) (outside v hn)
      exact inside c
  have loss : N (S.image (precomp e)) + L.card ≤ N S := by
    apply drop_set e (dupLead_atom 3 w)
    · intro k hk
      rcases Finset.mem_union.mp hk with d | c
      · exact present k d
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp c
      exact ⟨u,sub hu,(fresh u hu).1,rfl⟩
    intro f hf mem
    by_cases nt : Triv (precomp e f)
    · exact Or.inl nt
    right
    rcases Finset.mem_union.mp mem with d | c
    · obtain ⟨v,hv,t,out,eq⟩ := (killed f hf d).resolve_left nt
      by_cases cv : norm v ∈ C.image norm
      · obtain ⟨r,hr,tr,orr,er⟩ := child v cv (fun a => nt ((triv_congr eq).mp a))
        exact ⟨r,hr,tr,orr,er.trans eq⟩
      exact ⟨v,hv,t,fun a => (Finset.mem_union.mp a).elim out cv,eq⟩
    exact child f c nt
  have dis : Disjoint (C.image norm) K := by
    apply Finset.disjoint_left.mpr
    intro k hk
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    exact outside u (fresh u hu).2
  have same : D ∩ C.image norm = dupDeaths S ∩ C.image norm := by
    ext k
    simp only [D,Finset.mem_inter,Finset.mem_union]
    exact ⟨fun ⟨a,b⟩ => ⟨a.resolve_right (Finset.disjoint_left.mp dis b),b⟩,
      fun ⟨a,b⟩ => ⟨Or.inl a,b⟩⟩
  have x := Finset.card_union_add_card_inter D (C.image norm)
  rw [same] at x
  have y := Finset.card_union_add_card_inter (dupDeaths S) (C.image norm)
  change (dupDeaths S).card + 3 = D.card at hc
  have ceil : N S ≤ N (S.image (precomp e)) + 7 := h.dupLead_loss hF hS hW
  unfold L at loss
  omega

/-- Binary gates can be counted along a chain when one input becomes
constant or the two inputs coincide up to complement after duplication. -/
theorem ExactMaskP.dup_gate_chains (h : ExactMaskP w S) (hF : IsSort F)
    (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (C : Finset (BF (3 * (w+2)))) (sub : C ⊆ S)
    (fresh : ∀ u ∈ C, ¬Triv u ∧ ∀ i : Fin 3, norm u ≠ norm (isoPsi F (.inl i)))
    (rank : BF (3 * (w+2)) → ℕ)
    (gate : ∀ u ∈ C, ∃ g v, IsWire S g ∧ IsWire S v ∧
      ((∃ b, precomp (dupLead 3 w) g = fun _ => b) ∨
        norm (precomp (dupLead 3 w) g) = norm (precomp (dupLead 3 w) v)) ∧
      (norm v ∈ C.image norm → rank (norm v) < rank (norm u)) ∧
      (∀ i : Fin 3, norm v ≠ norm (isoPsi F (.inl i))) ∧
      ∃ op : Bool → Bool → Bool, u = fun z => op (g z) (v z)) :
    (dupDeaths S ∪ C.image norm).card ≤ 4 := by
  apply h.dup_unary_chains hF hS hW C sub fresh rank
  intro u hu _
  obtain ⟨g,v,_,hv,hg,prior,hn,op,rfl⟩ := gate u hu
  obtain ⟨φ,hφ⟩ : ∃ φ : Bool → Bool, precomp (dupLead 3 w) g =
      fun z => φ (precomp (dupLead 3 w) v z) := by
    rcases hg with ⟨b,hb⟩ | eq
    · exact ⟨fun _ => b,hb⟩
    rcases norm_eq_cases eq with t | t
    · exact ⟨id,t⟩
    · exact ⟨Bool.not,t⟩
  refine ⟨v,hv,hn,prior,fun a => op (φ a) a,?_⟩
  funext z
  exact congrArg (fun a => op a (v (dupLead 3 w z))) (congrFun hφ z)

/-- Children of parents made constant by duplication cost a class each, provided
their other inputs lie outside the selected children and leading ranks.
The union counts children that themselves become trivial only once. -/
theorem ExactMaskP.dup_constant_children (h : ExactMaskP w S) (hF : IsSort F)
    (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p))
    (C : Finset (BF (3 * (w+2)))) (sub : C ⊆ S)
    (fresh : ∀ u ∈ C, ¬Triv u ∧ ∀ i : Fin 3, norm u ≠ norm (isoPsi F (.inl i)))
    (gate : ∀ u ∈ C, ∃ g v, IsWire S g ∧ IsWire S v ∧
      (∃ b, precomp (dupLead 3 w) g = fun _ => b) ∧
      norm v ∉ C.image norm ∧ (∀ i : Fin 3, norm v ≠ norm (isoPsi F (.inl i))) ∧
      ∃ op : Bool → Bool → Bool, u = fun z => op (g z) (v z)) :
    (dupDeaths S ∪ C.image norm).card ≤ 4 := by
  apply h.dup_unary_chains hF hS hW C sub fresh (fun _ => 0)
  intro u hu _
  obtain ⟨g,v,_,hv,⟨b,hb⟩,out,hn,op,rfl⟩ := gate u hu
  refine ⟨v,hv,hn,fun mem => (out mem).elim,op b,?_⟩
  funext z
  exact congrArg (fun a => op a (v (dupLead 3 w z))) (congrFun hb z)

end SortVsCheck
