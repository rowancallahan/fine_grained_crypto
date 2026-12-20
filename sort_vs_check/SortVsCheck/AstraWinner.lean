module

public import SortVsCheck.AstraMaskRank
public import SortVsCheck.IsolationOne
public import SortVsCheck.Phi
public import SortVsCheck.TwoKeyBase8

@[expose] public section
namespace SortVsCheck
open scoped Classical

def fullWinner {w : ℕ} (k : Fin 3) (z : Fin (3 * (w+2)) → Bool) :=
  ofKeys fun i j => if i = k then true else z (pos i j)

theorem fullWinner_atom {w : ℕ} (k : Fin 3) (p : Fin (3 * (w+2))) :
    Atom (fun z => fullWinner k z p) := by
  obtain ⟨i,j,rfl⟩ := pos_surjective p
  by_cases h : i = k
  · exact Or.inl ⟨true,by funext z; simp [fullWinner,h]⟩
  exact Or.inr ⟨pos i j,by funext z; simp [fullWinner,h]⟩

/-- Dualize the winner slice, place the isolated minimum last, and
restrict to the standard two-key embedding. -/
theorem fullWinner_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (hT : SL T)
    (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    L ≤ N (T.image (precomp (fullWinner k))) := by
  let U := T.image (precomp (fullWinner k))
  let σ := Equiv.swap k (Fin.last 2)
  let P := permInp (w := w+2) σ
  let E := isoE 2 (w+1)
  let G := fun z => dualSort F (P z)
  have hs : IsSort G := hF.dualSort.perm σ
  have fixed (z) : zero {k} (fullWinner k (negIn (P (E z)))) = negIn (P (E z)) := by
    have top (i : Fin 3) : negIn (P (E z)) (pos i 0) = decide (i = k) := by
      change (!key (permInp σ (E z)) i 0) = _
      rw [key_permInp]
      by_cases hi : i = k
      · subst i
        simp [key,σ,E,isoE]
        exact embK_last 2 (w+2) (emb1n 2 (w+1) z) 0
      have ne : σ i ≠ Fin.last 2 := by
        rw [← show σ k = Fin.last 2 from Equiv.swap_apply_left _ _]
        exact σ.injective.ne hi
      obtain ⟨j,hj⟩ := Fin.eq_castSucc_of_ne_last ne
      rw [← hj]
      simp [key,E,isoE,hi]
    have win (j : Fin (w+2)) : negIn (P (E z)) (pos k j) = true := by
      change (!key (permInp σ (E z)) k j) = _
      rw [key_permInp,show σ k = Fin.last 2 from Equiv.swap_apply_left _ _]
      simp only [key,E,isoE,embK_last,Bool.not_false]
    funext p
    obtain ⟨i,j,rfl⟩ := pos_surjective p
    by_cases hi : i = k
    · subst i; simp [fullWinner,win]
    by_cases hj : j = 0
    · subst j
      simp [fullWinner,top,hi]
    simp [fullWinner,hj,hi]
  have sU : SL U := sl_cmp _ (fullWinner_atom k) hT
  have pa : ∀ p, Atom (fun z => P z p) := fun p => Or.inr ⟨keyIdx σ (w+2) p,rfl⟩
  have ea : ∀ p, Atom (fun z => E z p) := isoE_atom 2 (w+1)
  refine le_trans (hL _ (isoF G) hs.dropMin.lowSort1
    (sl_cmp E ea (sl_cmp P pa (sl_dual sU))) ?_)
    ((N_cmp_le E ea _).trans ((N_cmp_le P pa _).trans (N_dual_le U)))
  intro p
  obtain ⟨i,j,rfl⟩ := pos_surjective p
  rw [isoF_pos]
  have wire := isWire_cmp E ea (isWire_cmp P pa (isWire_dual
    (isWire_cmp _ (fullWinner_atom k) (hW (pos (Fin.rev i.succ) j.succ)))))
  have eq : precomp E (fun z => G z (pos i.succ j.succ)) =
      precomp E (precomp P (dual (precomp (fullWinner k)
        (fun z => F (zero {k} z) (pos (Fin.rev i.succ) j.succ))))) := by
    funext z
    simp only [G,dualSort,ofKeys_pos,precomp,dual,fixed]
  rw [eq]
  exact wire

/-- Dualize the winner slice, place the isolated minimum last, and
restrict to the standard two-key embedding. -/
theorem lastTop_one_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (hT : SL T)
    (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    L ≤ N (T.image (precomp (upd (pos k 0) true))) := by
  have eq : (T.image (precomp (upd (pos k 0) true))).image (precomp (fullWinner k)) =
      T.image (precomp (fullWinner k)) := by
    rw [Finset.image_image]
    congr 1
    funext f z
    exact congrArg f (upd_eq_self (by simp [fullWinner]))
  have h := N_cmp_le _ (fullWinner_atom k) (T.image (precomp (upd (pos k 0) true)))
  rw [eq] at h
  exact (fullWinner_lower hL hF k hT hW).trans h

/-- Combine the two-key base bound and the masked loss on the same slice. -/
theorem muxResidual_tight_winner_interval {w B : ℕ} (hw : 2 ≤ w+1)
    (hB : SortFamBound 3 (w+1) B)
    {S : Finset (BF (3 * (w+2)))} {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hN : N (twoTopZeroW S i j) = B + 1) :
    let n := N ((twoTopZeroW S i j).image (precomp (upd (pos k 0) true)))
    4 * (w+1) ≤ n ∧ n + (w+1) ≤ B := by
  refine ⟨?_,muxResidual_tight_one_bound hw hB hF hS hW hij hik hjk hN⟩
  have ht : twoTopZeroW S i j = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
    have hR := univ_erase_pair i j k hjk hij hik
    have hz : ({j,k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hjk]
    rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  rw [ht]
  exact lastTop_one_lower (sortFamBound_two_4w hw) hF k (sl_cmp _ (zero_atom {k}) hS)
    (fun p => isWire_cmp _ (zero_atom {k}) (hW p))

/-- Fixing the entire winner makes each direct XOR partner a signed copy
of the mask, while every maximum low output becomes constant. -/
private theorem fullWinner_direct_rigidity {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (D : Finset (Fin (w+1))) (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i ∈ D, ∃ c, op i false c ≠ op i true c)
    (hW : ∀ i, IsWire T (maxLowResidual F k i)) :
    N (T.image (precomp (fullWinner k))) + ((w+1) + D.card) ≤ N T ∧
    (N (T.image (precomp (fullWinner k))) + ((w+1) + D.card) = N T → ¬Triv g →
      ¬Triv (precomp (fullWinner k) g) ∧
      ∀ u ∈ T, ¬Triv u → IndepOf (pos k 0) u →
        norm (precomp (fullWinner k) u) = norm (precomp (fullWinner k) g) →
        norm u = norm g) := by
  have : Nontrivial (Fin (w+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let e := fullWinner (w := w) k
  let f := maxLowResidual F k
  let A := Finset.univ.image (fun i => norm (f i))
  let C := D.image (fun i => norm (v i))
  have nt (i) : ¬Triv (f i) := fun a =>
    (maxLowResidual_zero_classes hF k).1 i (triv_cmp _ (upd_atom (pos k 0) false) a)
  have fi : Function.Injective (fun i => norm (f i)) :=
    fun _ _ a => (maxLowResidual_zero_classes hF k).2 (cmp_congr (upd (pos k 0) false) a)
  have vi := lastTop_direct_partners_injective hw hF k hg v op gate
  have dis : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨i,di,he⟩ := Finset.mem_image.mp hq'
    exact lastTop_partner_not_rank hw hF k 2 i j hg (op i) (gate i) (essential i di) he
  have card : (A ∪ C).card = ((w+1) + D.card) := by
    rw [Finset.card_union_of_disjoint dis]
    simp [A,C,Finset.card_image_of_injective _ fi,Finset.card_image_of_injective _ vi]
  have outside : norm g ∉ A ∪ C := by
    intro a
    rcases Finset.mem_union.mp a with ha | hc
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp ha
      obtain ⟨s,hs⟩ := exists_ne i
      obtain ⟨x,hx,ox⟩ := lastTop_mask_pattern hF k s (hg s) (fun _ => false) true
      obtain ⟨y,hy,oy⟩ := lastTop_mask_pattern hF k s (hg s) (fun _ => false) false
      have x0 : f i x = false := ox i hs.symm
      have y0 : f i y = false := oy i hs.symm
      rcases norm_eq_cases eq with he | he
      · simp [he,hx] at x0
      · simp [he,hy] at y0
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hc
    have thru : ∀ j, Mask.Thru (pos k 0) (v i) (f j) := by
      intro j
      obtain ⟨K,hK⟩ := hg j
      rcases norm_eq_cases eq with h | h
      · exact ⟨K,by simpa [h,f] using hK⟩
      · exact ⟨fun b => K (!b),by simpa [h,f] using hK⟩
    exact lastTop_no_two_transmitting_parents (by omega) hF k i hg thru (op i) (gate i)
  have nv (i) : ¬Triv (v i) := by
    intro tr
    have mixed := lastTop_direct_partner_mixed (by omega) hF k i hg (op i) (gate i)
    obtain ⟨z,_,ne⟩ := mixed false
    rcases tr with ⟨b,hb⟩ | ⟨p,b,hb⟩
    · simp [hb] at ne
    by_cases hp : p = pos k 0
    · obtain ⟨y,_,ny⟩ := mixed true
      subst p
      cases b <;> simp [hb] at ny
    simp [hb,upd_ne hp] at ne
  have constant (i) (z) : f i (e z) = true := by
    have a := congrFun (maxLowResidual_one_literal hF k i) (e z)
    simp only [precomp,upd_eq_self (show e z (pos k 0) = true by simp [e,fullWinner])] at a
    exact a.trans (by simp [e,fullWinner])
  have merge (i) (di : i ∈ D) : norm (precomp e (v i)) = norm (precomp e g) := by
    obtain ⟨s,hs⟩ := exists_ne i
    obtain ⟨b,hb⟩ := lastTop_direct_xor hF k hs.symm (hg s) (op i) (gate i) (essential i di)
    have eq : precomp e (v i) = fun z => xor (!b) (precomp e g z) := by
      funext z
      have a := constant i z
      simp only [f,gate,hb] at a
      simp only [precomp]
      revert a; generalize g (e z) = x; generalize v i (e z) = y; cases b <;> cases x <;> cases y <;> decide
    rw [eq]
    cases b <;> simp [norm_not]
  have present : ∀ q ∈ A ∪ C, ∃ u ∈ T, ¬Triv u ∧ norm u = q := by
    intro q hq
    rcases Finset.mem_union.mp hq with a | c
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
      exact ⟨f i,(hW i).resolve_left (fun h => nt i (atom_triv h)),nt i,rfl⟩
    obtain ⟨i,di,rfl⟩ := Finset.mem_image.mp c
    exact ⟨v i,(hv i).resolve_left (fun h => nv i (atom_triv h)),nv i,rfl⟩
  have killed : ∀ u ∈ T, norm u ∈ A ∪ C → Triv (precomp e u) ∨
      ∃ r ∈ T, ¬Triv r ∧ norm r ∉ A ∪ C ∧ norm (precomp e r) = norm (precomp e u) := by
    intro u _ hu
    rcases Finset.mem_union.mp hu with a | c
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp a
      exact Or.inl ((triv_congr (cmp_congr e eq)).mp (.inl ⟨true,funext (constant i)⟩))
    obtain ⟨i,di,eq⟩ := Finset.mem_image.mp c
    have ge := (merge i di).symm.trans (cmp_congr e eq)
    by_cases tr : Triv g
    · exact Or.inl ((triv_congr ge).mp (triv_cmp e (fullWinner_atom k) tr))
    exact Or.inr ⟨g,gm,tr,outside,ge⟩

  constructor
  · have h := drop_set e (fullWinner_atom k) _ present killed
    rwa [card] at h
  intro eq ng
  have rigid := drop_set_tight e (fullWinner_atom k) _ present killed
    (by rw [card]; exact eq) gm ng outside
  refine ⟨rigid.1,?_⟩
  intro u hu nu iu
  apply rigid.2 u hu nu
  intro bad
  rcases Finset.mem_union.mp bad with a | c
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp a
    have ind := Mask.indepOf_congr hi.symm iu
    have low := (maxLowResidual_zero_classes hF k).1 i
    have high := maxLowResidual_one_literal hF k i
    change precomp (upd (pos k 0) true) (f i) = _ at high
    rw [precomp_upd_of_indep ind true] at high
    change ¬Triv (precomp (upd (pos k 0) false) (f i)) at low
    rw [precomp_upd_of_indep ind false,high] at low
    exact low (atom_triv (.inr ⟨_,rfl⟩))
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp c
  have ind := Mask.indepOf_congr hi.symm iu
  obtain ⟨z,_,ne⟩ := lastTop_direct_partner_mixed (by omega) hF k i hg (op i) (gate i) false
  simp [ind z true,ind z false] at ne

/-- The maximum outputs and their direct partners disappear together. -/
theorem fullWinner_direct_loss {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i, ∃ c, op i false c ≠ op i true c)
    (hW : ∀ i, IsWire T (maxLowResidual F k i)) :
    N (T.image (precomp (fullWinner k))) + 2 * (w+1) ≤ N T := by
  have loss := (fullWinner_direct_rigidity hw hF k Finset.univ v hg gm hv op gate
    (fun i _ => essential i) hW).1
  simpa [two_mul] using loss

/-- A nontrivial mask read from the top and an independent wire costs one
additional class, including when the reader merges with its partner. -/
private theorem fullWinner_selected_loss {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (D : Finset (Fin (w+1))) (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (ng : ¬Triv g) (dg : ¬IndepOf (pos k 0) g)
    {r : BF (3 * (w+2))} (wr : IsWire T r) (ir : IndepOf (pos k 0) r)
    (readOp : Bool → Bool → Bool) (reader : g = fun z => readOp (z (pos k 0)) (r z))
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i ∈ D, ∃ c, op i false c ≠ op i true c)
    (hW : ∀ i, IsWire T (maxLowResidual F k i)) :
    N (T.image (precomp (fullWinner k))) + ((w+1) + D.card) + 1 ≤ N T := by
  obtain ⟨le,rigid⟩ := fullWinner_direct_rigidity hw hF k D v hg gm hv op gate essential hW
  by_contra bad
  obtain ⟨surv,inj⟩ := rigid (by omega) ng
  let e := fullWinner (w := w) k
  have eq : precomp e g = fun z => readOp true (precomp e r z) := by
    funext z
    simp [precomp,reader,e,fullWinner]
  rcases comp_bool (readOp true) (precomp e r) with ⟨b,hb⟩ | h
  · exact surv (.inl ⟨b,eq.trans hb⟩)
  rw [← eq] at h
  have nr : ¬Triv r := fun tr => surv ((triv_congr h).mpr (triv_cmp e (fullWinner_atom k) tr))
  exact dg (Mask.indepOf_congr (inj r (wr.resolve_left (fun a => nr (atom_triv a))) nr ir h.symm) ir)

/-- Each selected essential direct output adds a loss, with no decoding
assumption on the remaining maximum bits. -/
theorem fullWinner_partial_loss {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (D : Finset (Fin (w+1))) (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (ng : ¬Triv g) (dg : ¬IndepOf (pos k 0) g)
    {r : BF (3 * (w+2))} (wr : IsWire T r) (ir : IndepOf (pos k 0) r)
    (readOp : Bool → Bool → Bool) (reader : g = fun z => readOp (z (pos k 0)) (r z))
    (hv : ∀ i ∈ D, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i ∈ D, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i ∈ D, ∃ c, op i false c ≠ op i true c)
    (hW : ∀ i, IsWire T (maxLowResidual F k i)) :
    N (T.image (precomp (fullWinner k))) + ((w+1) + D.card) + 1 ≤ N T := by
  -- Outside D use the output itself and the second projection as a
  -- bookkeeping identity. No gate or partner is charged there.
  let u := fun i => if i ∈ D then v i else maxLowResidual F k i
  let p := fun i => if i ∈ D then op i else fun _ y => y
  apply fullWinner_selected_loss hw hF k D u hg gm ng dg wr ir readOp reader _ p _ _ hW
  · intro i
    by_cases hi : i ∈ D
    · simpa [u,hi] using hv i hi
    simpa [u,hi] using hW i
  · intro i
    by_cases hi : i ∈ D
    · simpa [p,u,hi] using gate i hi
    simp [p,u,hi]
  · intro i hi
    simpa [p,hi] using essential i hi

/-- A nontrivial mask read from the top and an independent wire costs one
additional class, including when the reader merges with its partner. -/
theorem fullWinner_reader_loss {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (ng : ¬Triv g) (dg : ¬IndepOf (pos k 0) g)
    {r : BF (3 * (w+2))} (wr : IsWire T r) (ir : IndepOf (pos k 0) r)
    (readOp : Bool → Bool → Bool) (reader : g = fun z => readOp (z (pos k 0)) (r z))
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i, ∃ c, op i false c ≠ op i true c)
    (hW : ∀ i, IsWire T (maxLowResidual F k i)) :
    N (T.image (precomp (fullWinner k))) + 2 * (w+1) + 1 ≤ N T := by
  have loss := fullWinner_selected_loss hw hF k Finset.univ v hg gm ng dg wr ir readOp reader
    hv op gate (fun i _ => essential i) hW
  simpa [two_mul] using loss

/-- The two-key sorter and the two lost groups give a joint lower bound. -/
theorem fullWinner_direct_lower {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i, ∃ c, op i false c ≠ op i true c)
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    6 * (w+1) ≤ N T := by
  have lower := fullWinner_lower (sortFamBound_two_4w (by omega : 2 ≤ w+1)) hF k hT hW
  have loss := fullWinner_direct_loss hw hF k v hg gm hv op gate essential
    (fun i => hW (pos 2 i.succ))
  omega

/-- Any lower bound for two-key sorting adds to the reader, direct
partners and maximum outputs. -/
theorem fullWinner_reader_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L) (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (ng : ¬Triv g) (dg : ¬IndepOf (pos k 0) g)
    {r : BF (3 * (w+2))} (wr : IsWire T r) (ir : IndepOf (pos k 0) r)
    (readOp : Bool → Bool → Bool) (reader : g = fun z => readOp (z (pos k 0)) (r z))
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i, ∃ c, op i false c ≠ op i true c)
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    L + 2 * (w+1) + 1 ≤ N T := by
  have lower := fullWinner_lower hL hF k hT hW
  have loss := fullWinner_reader_loss hw hF k v hg gm ng dg wr ir readOp reader hv op gate
    essential (fun i => hW (pos 2 i.succ))
  omega

/-- The two-key lower bound adds to all maximum outputs, the selected
direct partners and the masking reader. -/
theorem fullWinner_partial_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L) (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (D : Finset (Fin (w+1))) (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (ng : ¬Triv g) (dg : ¬IndepOf (pos k 0) g)
    {r : BF (3 * (w+2))} (wr : IsWire T r) (ir : IndepOf (pos k 0) r)
    (readOp : Bool → Bool → Bool) (reader : g = fun z => readOp (z (pos k 0)) (r z))
    (hv : ∀ i ∈ D, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i ∈ D, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i ∈ D, ∃ c, op i false c ≠ op i true c)
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    L + (w+1) + D.card + 1 ≤ N T := by
  have lower := fullWinner_lower hL hF k hT hW
  have loss := fullWinner_partial_loss hw hF k D v hg gm ng dg wr ir readOp reader
    hv op gate essential (fun i => hW (pos 2 i.succ))
  omega

end SortVsCheck
