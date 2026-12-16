module

public import SortVsCheck.CmpB2Slope3
public import SortVsCheck.NoShareDisjoint

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- A factor through a binary gate depending on its second argument cannot
depend on the first input alone, even with arbitrary other coordinates. -/
theorem fac_indep_left_of_indep_right {m : ℕ} {x y : Fin m} (hxy : x ≠ y)
    {G : Bool → Bool → Bool} {f : BF m}
    (hy : ¬IndepOf y (fun z : Fin m → Bool => G (z x) (z y)))
    (hf : Fac x y G f) (hi : IndepOf y f) : IndepOf x f := by
  have hex : ∃ a, G a false ≠ G a true := by
    by_contra hn
    apply hy
    intro z c
    have h : G (z x) false = G (z x) true := by
      by_contra hh
      exact hn ⟨z x, hh⟩
    simp only [upd_ne hxy, upd_same]
    cases c <;> cases z y <;> simp_all
  have overlap : ∀ op : Bool → Bool → Bool,
      (∃ a, op a false ≠ op a true) → ∃ b c, op false b = op true c := by decide
  obtain ⟨b,c,he⟩ := overlap G hex
  intro z d
  have compare : f (upd x false z) = f (upd x true z) := by
    rw [← hi (upd x false z) b, ← hi (upd x true z) c]
    apply hf
    · intro i hx hy'
      simp [upd_ne hx, upd_ne hy']
    · simpa [upd_same, upd_ne hxy] using he
  have current : upd x (z x) z = z := upd_eq_self rfl
  rw [← current]
  rw [updC_idem]
  cases d <;> cases hz : z x <;> simp_all

private theorem indep_fixv_any {m : ℕ} {f : BF m} {q t : Fin m}
    (c : Bool) (h : IndepOf q f) : IndepOf q (fixv t c f) := by
  by_cases he : q = t
  · subst q
    intro z d
    change f (upd t c (upd t d z)) = f (upd t c z)
    rw [updC_idem]
  · exact indep_fixv he c h

/-- Two comparison chains on disjoint essential supports cost the sum of
their weights in any straight-line family that supplies both wires. -/
theorem ch_lower_disjoint {m : ℕ} : ∀ (k : ℕ) (S : Finset (BF m)), N S ≤ k → SL S →
    ∀ (f g : BF m) (a b p q : ℕ), Ch 3 f a p → Ch 3 g b q →
      IsWire S f → IsWire S g →
      (∀ t, IndepOf t f ∨ IndepOf t g) → a + b ≤ N S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk hS f g a b p q hf hg hF hG hd
    by_cases ha : a = 0
    · simpa [ha] using ch_lower k S hk hS g b q hg hG
    by_cases hb : b = 0
    · simpa [hb] using ch_lower k S hk hS f a p hf hF
    have hfT := hf.not_triv (by decide : 1 ≤ 3) (by omega : 1 ≤ a)
    have hgT := hg.not_triv (by decide : 1 ≤ 3) (by omega : 1 ≤ b)
    have hfM := hF.resolve_left (fun h => hfT (atom_triv h))
    have hgM := hG.resolve_left (fun h => hgT (atom_triv h))
    have step (t : Fin m) (c : Bool) (loss a' b' p' q' : ℕ)
        (hp : 1 ≤ loss) (hl : N (S.image (precomp (upd t c))) + loss ≤ N S)
        (hf' : Ch 3 (fixv t c f) a' p') (hg' : Ch 3 (fixv t c g) b' q')
        (hcost : a + b ≤ a' + b' + loss) : a+b ≤ N S := by
      have hrec := ih _ (by omega) _ le_rfl (sl_cmp _ (upd_atom t c) hS)
        _ _ _ _ _ _ hf' hg' (isWire_cmp _ (upd_atom t c) hF)
        (isWire_cmp _ (upd_atom t c) hG)
        (fun v => (hd v).imp (indep_fixv_any c) (indep_fixv_any c))
      omega
    by_cases hp : 1 ≤ p
    · obtain ⟨t,c,a',p',hdep,hf',hc,_⟩ := hf.remove_single (by decide) hp
      have hgi := (hd t).resolve_left hdep
      exact step t c 1 a' b p' q le_rfl (kill_one hS t c ⟨f,hfM,hfT,hdep⟩)
        hf' (by rwa [indep_self_fixv c hgi]) (by omega)
    by_cases hq : 1 ≤ q
    · obtain ⟨t,c,b',q',hdep,hg',hc,_⟩ := hg.remove_single (by decide) hq
      have hfi := (hd t).resolve_right hdep
      exact step t c 1 a b' p q' le_rfl (kill_one hS t c ⟨g,hgM,hgT,hdep⟩)
        (by rwa [indep_self_fixv c hfi]) hg' (by omega)
    obtain ⟨x,y,hxy,G,hGM,hGT,hcase⟩ := dichotomy hS hfM hfT
    rcases hcase with ⟨t,_,hl⟩ | hfac
    · rcases hd t with hfi | hgi
      · obtain ⟨c,b',q',hg',hc,_⟩ := hg.restrict (by decide : 2 ≤ 3) t
        exact step t c 2 a b' p q' (by decide) (hl c)
          (by rwa [indep_self_fixv c hfi]) hg' (by omega)
      · obtain ⟨c,a',p',hf',hc,_⟩ := hf.restrict (by decide : 2 ≤ 3) t
        exact step t c 2 a' b p' q (by decide) (hl c)
          hf' (by rwa [indep_self_fixv c hgi]) (by omega)
    · have unused (t : Fin m)
          (hdep : ¬IndepOf t (fun z : Fin m → Bool => G (z x) (z y)))
          (hfi : IndepOf t f) (hgi : IndepOf t g) : a+b ≤ N S :=
        step t false 1 a b p q le_rfl (kill_one hS t false ⟨_,hGM,hGT,hdep⟩)
          (by rwa [indep_self_fixv false hfi]) (by rwa [indep_self_fixv false hgi]) (by omega)
      have hx := gate_dep_x hxy G hGT
      have hy := gate_dep_y hxy G hGT
      have covered (u : BF m) (hu : Fac x y G u) :
          IndepOf x u ↔ IndepOf y u := by
        constructor
        · exact fac_indep_left_of_indep_right hxy.symm hx ((fac_symm).2 hu)
        · exact fac_indep_left_of_indep_right hxy hy hu
      have hff := hfac f hfM hfT
      have hgg := hfac g hgM hgT
      rcases hd x with hfi | hgi
      · by_cases hgi : IndepOf x g
        · exact unused x hx hfi hgi
        · exact False.elim (not_fac_of_threeSub hxy G
            (hg.threeSub (by decide) (by omega) (by omega) x y hxy hgi
              (fun h => hgi ((covered g hgg).2 h))) hgg)
      · by_cases hfi : IndepOf x f
        · exact unused x hx hfi hgi
        · exact False.elim (not_fac_of_threeSub hxy G
            (hf.threeSub (by decide) (by omega) (by omega) x y hxy hfi
              (fun h => hfi ((covered f hff).2 h))) hff)

private theorem ch_fixv_keep {m : ℕ} {f : BF m} {a p : ℕ}
    (hc : Ch 3 f a p) (t : Fin m) (c : Bool)
    (h : 0 < a → IndepOf t f) : Ch 3 (fixv t c f) a p := by
  by_cases ha : a = 0
  · subst a
    cases hc with
    | triv ht => exact Ch.triv (triv_cmp _ (upd_atom t c) ht)
  · rwa [indep_self_fixv c (h (by omega))]

/-- The weights of finitely many chains on pairwise disjoint essential
supports add, including chains of weight zero. -/
theorem ch_lower_disjoint_family {m : ℕ} {ι : Type*} (I : Finset ι) :
    ∀ (k : ℕ) (S : Finset (BF m)), N S ≤ k → SL S →
    ∀ (f : ι → BF m) (a p : ι → ℕ),
      (∀ i ∈ I, Ch 3 (f i) (a i) (p i)) →
      (∀ i ∈ I, IsWire S (f i)) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ t, IndepOf t (f i) ∨ IndepOf t (f j)) →
      ∑ i ∈ I, a i ≤ N S := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk hS f a p hCh hW hd
    by_cases hpos : ∃ i ∈ I, 0 < a i
    swap
    · have hz : ∑ i ∈ I, a i = 0 := Finset.sum_eq_zero fun i hi =>
        Nat.eq_zero_of_not_pos (fun h => hpos ⟨i,hi,h⟩)
      omega
    obtain ⟨r, hr, ha⟩ := hpos
    have nontriv (i : ι) (hi : i ∈ I) (h : 0 < a i) : ¬Triv (f i) :=
      (hCh i hi).not_triv (by decide) h
    have members (i : ι) (hi : i ∈ I) (h : 0 < a i) : f i ∈ S :=
      (hW i hi).resolve_left (fun hA => nontriv i hi h (atom_triv hA))
    have keep (i : ι) (hi : i ∈ I) (t : Fin m) (c : Bool)
        (h : 0 < a i → IndepOf t (f i)) : Ch 3 (fixv t c (f i)) (a i) (p i) := by
      exact ch_fixv_keep (hCh i hi) t c h
    have step (t : Fin m) (c : Bool) (loss : ℕ) (a' p' : ι → ℕ)
        (hp : 1 ≤ loss) (hl : N (S.image (precomp (upd t c))) + loss ≤ N S)
        (hc : ∀ i ∈ I, Ch 3 (fixv t c (f i)) (a' i) (p' i))
        (hcost : (∑ i ∈ I, a i) ≤ (∑ i ∈ I, a' i) + loss) :
        (∑ i ∈ I, a i) ≤ N S := by
      have hrec := ih _ (by omega) _ le_rfl (sl_cmp _ (upd_atom t c) hS)
        _ _ _ hc (fun i hi => isWire_cmp _ (upd_atom t c) (hW i hi))
        (fun i hi j hj hn v => (hd i hi j hj hn v).imp (indep_fixv_any c) (indep_fixv_any c))
      omega
    have one (i : ι) (hi : i ∈ I) (t : Fin m) (c : Bool) (loss a' p' : ℕ)
        (hp : 1 ≤ loss) (hl : N (S.image (precomp (upd t c))) + loss ≤ N S)
        (hdep : ¬IndepOf t (f i)) (hc : Ch 3 (fixv t c (f i)) a' p')
        (hcost : a i ≤ a' + loss) : (∑ j ∈ I, a j) ≤ N S := by
      apply step t c loss (Function.update a i a') (Function.update p i p') hp hl
      · intro j hj
        by_cases hji : j = i
        · subst j
          simpa using hc
        · simpa [Function.update_of_ne hji] using
            keep j hj t c (fun _ => (hd j hj i hi hji t).resolve_right hdep)
      · rw [Finset.sum_update_of_mem hi, Finset.sdiff_singleton_eq_erase]
        have he := Finset.sum_erase_add I a hi
        omega
    by_cases hs : ∃ i ∈ I, 1 ≤ p i
    · obtain ⟨i,hi,hpi⟩ := hs
      obtain ⟨t,c,a',p',hdep,hc,hw,_⟩ := (hCh i hi).remove_single (by decide) hpi
      have hn : 0 < a i := by omega
      exact one i hi t c 1 a' p' le_rfl
        (kill_one hS t c ⟨_,members i hi hn,nontriv i hi hn,hdep⟩) hdep hc (by omega)
    obtain ⟨x,y,hxy,G,hGM,hGT,hcase⟩ := dichotomy hS (members r hr ha) (nontriv r hr ha)
    rcases hcase with ⟨t,_,hl⟩ | hfac
    · by_cases hdep : ∃ i ∈ I, 0 < a i ∧ ¬IndepOf t (f i)
      · obtain ⟨i,hi,_,hdi⟩ := hdep
        obtain ⟨c,a',p',hc,hw,_⟩ := (hCh i hi).restrict (by decide : 2 ≤ 3) t
        exact one i hi t c 2 a' p' (by decide) (hl c) hdi hc (by omega)
      · exact step t false 2 a p (by decide) (hl false)
          (fun i hi => keep i hi t false (by
            intro ha
            by_contra hdi
            exact hdep ⟨i,hi,ha,hdi⟩)) (by omega)
    · have hx := gate_dep_x hxy G hGT
      have hy := gate_dep_y hxy G hGT
      have hnone (i : ι) (hi : i ∈ I) (ha : 0 < a i) : IndepOf x (f i) := by
        by_contra hdep
        have hf := hfac _ (members i hi ha) (nontriv i hi ha)
        have hdy : ¬IndepOf y (f i) :=
          fun hi' => hdep (fac_indep_left_of_indep_right hxy hy hf hi')
        have hp : p i = 0 := by
          by_contra hp
          exact hs ⟨i,hi,by omega⟩
        exact not_fac_of_threeSub hxy G
          ((hCh i hi).threeSub (by decide) hp ha x y hxy hdep hdy) hf
      exact step x false 1 a p le_rfl (kill_one hS x false ⟨_,hGM,hGT,hx⟩)
        (fun i hi => keep i hi x false (hnone i hi)) (by omega)

/-- Disjoint width-w B₂ comparisons each contribute their chain bound. -/
theorem disjLE_size_ge_three {k w : ℕ}
    {C : Circuit (fullSignature 2 Bool) (k * (2 * w)) k}
    (hC : ComputesDisjLE k w C) : k * (3 * w - 2) ≤ C.size := by
  cases w with
  | zero => simp
  | succ w =>
    let lo := fun (r : Fin k) (j : Fin (w+1)) => pos r (pos (0 : Fin 2) j)
    let hi := fun (r : Fin k) (j : Fin (w+1)) => pos r (pos (1 : Fin 2) j)
    let F := fun r => LEG (lo r) (hi r)
    let S := gateSet C.program B2
    have hS : SL S := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
    have hw (r : Fin k) : IsWire S (F r) := by
      have he : F r = fun z => C.eval B2 z r := by
        funext z
        rw [hC]
        rfl
      rw [he]
      exact isWire_wireFunction _ _ _
    have ch (r : Fin k) : Ch 3 (F r) (3*w+1) 1 :=
      ch_LEG (by decide) w (lo r) (hi r)
        (fun _ _ h => (pos_injective (pos_injective h).2).2)
        (fun _ _ h => (pos_injective (pos_injective h).2).2)
        (fun _ _ h => (by decide : (0 : Fin 2) ≠ 1) (pos_injective (pos_injective h).2).1)
    have hd (r s : Fin k) (hrs : r ≠ s) (t : Fin (k * (2 * (w+1)))) :
        IndepOf t (F r) ∨ IndepOf t (F s) := by
      by_cases ht : ∃ j : Fin (2 * (w+1)), t = pos r j
      · obtain ⟨j,rfl⟩ := ht
        exact Or.inr (LEG_indep (fun _ h => hrs (pos_injective h).1.symm)
          (fun _ h => hrs (pos_injective h).1.symm))
      · exact Or.inl (LEG_indep (fun j h => ht ⟨pos (0 : Fin 2) j,h.symm⟩)
          (fun j h => ht ⟨pos (1 : Fin 2) j,h.symm⟩))
    have hlow := ch_lower_disjoint_family Finset.univ _ S le_rfl hS F
      (fun _ => 3*w+1) (fun _ => 1) (fun i _ => ch i) (fun i _ => hw i)
      (fun i _ j _ h => hd i j h)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
    have hs : N S ≤ C.size := (N_le_card S).trans
      (by simpa [S, gateSet] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))))
    have he : 3 * (w+1) - 2 = 3*w+1 := by omega
    rw [he]
    exact hlow.trans hs

/-- Two disjoint width-w B₂ comparisons cost at least twice the chain bound. -/
theorem two_disjLE_size_ge_three {w : ℕ}
    {C : Circuit (fullSignature 2 Bool) (2 * (2 * w)) 2}
    (hC : ComputesDisjLE 2 w C) : 2 * (3 * w - 2) ≤ C.size :=
  disjLE_size_ge_three hC

end SortVsCheck
