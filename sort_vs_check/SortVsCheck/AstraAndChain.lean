module

public import SortVsCheck.CmpB2Slope3

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- Either setting of any bit of a positive pair-only chain leaves
a row on which that chain is true. -/
theorem Ch.exists_true_fixv {m : ℕ} {f : BF m} {n : ℕ}
    (hf : Ch 3 f n 0) (hn : 0 < n) (t : Fin m) (c : Bool) :
    ∃ z, fixv t c f z = true := by
  cases hf with
  | triv => omega
  | @pair a b pa pb R n s hab hC hIa hIb htail =>
    obtain ⟨z, hz⟩ := exists_val hC true
    have flip (a b : Bool) : xor a (xor a b) = b := by cases a <;> cases b <;> rfl
    by_cases hta : t = a
    · subst t
      refine ⟨upd b (xor pb (xor pa c)) z, ?_⟩
      change prl a b pa pb R (upd a c (upd b (xor pb (xor pa c)) z)) = true
      simp [prl, upd_ne hab.symm, flip]
      rwa [hIa, hIb]
    · by_cases htb : t = b
      · subst t
        refine ⟨upd a (xor pa (xor pb c)) z, ?_⟩
        change prl a b pa pb R (upd b c (upd a (xor pa (xor pb c)) z)) = true
        simp [prl, upd_ne hab, flip]
        rwa [hIb, hIa]
      · refine ⟨upd a pa (upd b (!pb) z), ?_⟩
        change prl a b pa pb R (upd t c (upd a pa (upd b (!pb) z))) = true
        simp [prl, upd_ne (Ne.symm hta), upd_ne (Ne.symm htb), upd_ne hab.symm]

private theorem merge_cofactors {m : ℕ} {f g : BF m}
    (hd : ∀ i, IndepOf i f ∨ IndepOf i g)
    {x y : Fin m} (hxy : x ≠ y) (hfy : IndepOf y f) (hgx : IndepOf x g)
    (u v : Fin m → Bool) :
    ∃ z : Fin m → Bool, ∀ a b,
      f (upd x a (upd y b z)) = f (upd x a u) ∧
      g (upd x a (upd y b z)) = g (upd y b v) := by
  let I := (Finset.univ : Finset (Fin m)).filter (fun i => IndepOf i f)
  let z := fun i => if i ∈ I then v i else u i
  refine ⟨z, fun a b => ⟨?_, ?_⟩⟩
  · rw [updC_comm hxy, hfy]
    apply indepSet_congr I (fun i hi => (Finset.mem_filter.mp hi).2)
    intro i hi
    by_cases h : i = x
    · subst i; simp
    · simp [upd_ne h, z, hi]
  · rw [hgx]
    apply indepSet_congr (Finset.univ \ I) (fun i hi => (hd i).resolve_left
      (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
    intro i hi
    by_cases h : i = y
    · subst i; simp
    · have hh : i ∈ I := by simpa using hi
      simp [upd_ne h, z, hh]

private theorem and_sub_left {m : ℕ} {f g : BF m}
    (hd : ∀ i, IndepOf i f ∨ IndepOf i g)
    {x y : Fin m} (hxy : x ≠ y) (hfx : ¬IndepOf x f) (hgy : ¬IndepOf y g)
    (hg : ∀ d, ∃ z, fixv y d g z = true)
    {p q : Bool × Bool} (hpq : p.1 ≠ q.1) :
    Sub (fun z => f z && g z) x y p q := by
  obtain ⟨u,hu⟩ := exists_flip hfx
  have he : f (upd x p.1 u) ≠ f (upd x q.1 u) := by
    cases hp : p.1 <;> cases hq : q.1 <;> simp_all [ne_comm]
  let d := if f (upd x p.1 u) then p.2 else q.2
  obtain ⟨v,hv⟩ := hg d
  obtain ⟨z,hz⟩ := merge_cofactors hd hxy ((hd y).resolve_right hgy)
    ((hd x).resolve_left hfx) u v
  refine ⟨z, ?_⟩
  simp only [(hz p.1 p.2).1, (hz p.1 p.2).2, (hz q.1 q.2).1, (hz q.1 q.2).2]
  change g (upd y d v) = true at hv
  cases hf : f (upd x p.1 u) <;> cases hf' : f (upd x q.1 u) <;>
    simp_all [d]

/-- A mixed pair of essential inputs to two disjoint positive pair-only
chains exposes three subfunctions of their conjunction. -/
theorem and_ch_threeSub_mixed {m : ℕ} {f g : BF m} {n k : ℕ}
    (hf : Ch 3 f n 0) (hg : Ch 3 g k 0) (hn : 0 < n) (hk : 0 < k)
    (hd : ∀ i, IndepOf i f ∨ IndepOf i g)
    {x y : Fin m} (hxy : x ≠ y) (hx : ¬IndepOf x f) (hy : ¬IndepOf y g) :
    ThreeSub (fun z => f z && g z) x y := by
  refine ⟨(false,false), (true,true), (true,false), ?_, ?_, ?_⟩
  · exact and_sub_left hd hxy hx hy (hg.exists_true_fixv hk y) (by decide)
  · exact and_sub_left hd hxy hx hy (hg.exists_true_fixv hk y) (by decide)
  · obtain ⟨z,hz⟩ := and_sub_left (fun i => (hd i).symm) hxy.symm hy hx
      (hf.exists_true_fixv hn x) (p := (true,true)) (q := (false,true)) (by decide)
    exact ⟨z, by simpa [updC_comm hxy, Bool.and_comm] using hz⟩

private theorem and_lift_sub {m : ℕ} {f g : BF m} {x y : Fin m}
    (hd : ∀ i, IndepOf i f ∨ IndepOf i g) (hx : IndepOf x g) (hy : IndepOf y g)
    (hg : ¬Cst g) {p q : Bool × Bool} (hs : Sub f x y p q) :
    Sub (fun z => f z && g z) x y p q := by
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := exists_val hg true
  let I := (Finset.univ : Finset (Fin m)).filter (fun i => IndepOf i f)
  let z := fun i => if i ∈ I then v i else u i
  have hf (a b : Bool) : f (upd x a (upd y b z)) = f (upd x a (upd y b u)) := by
    apply indepSet_congr I (fun i hi => (Finset.mem_filter.mp hi).2)
    intro i hi
    by_cases ha : i = x
    · subst i; simp
    · by_cases hb : i = y
      · subst i; simp [upd_ne ha]
      · simp [upd_ne ha, upd_ne hb, z, hi]
  have he (a b : Bool) : g (upd x a (upd y b z)) = true := by
    rw [hx, hy, ← hv]
    apply indepSet_congr (Finset.univ \ I) (fun i hi => (hd i).resolve_left
      (fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    intro i hi
    have hh : i ∈ I := by simpa using hi
    simp [z, hh]
  exact ⟨z, by simpa only [hf, he, Bool.and_true] using hu⟩

private theorem and_dep_left {m : ℕ} {f g : BF m} {x : Fin m}
    (hd : ∀ i, IndepOf i f ∨ IndepOf i g) (hf : ¬IndepOf x f)
    (hg : ¬Cst g) : ¬IndepOf x (fun z => f z && g z) := by
  obtain ⟨z,hz⟩ := exists_flip hf
  have hi := (hd x).resolve_left hf
  have hs : Sub f x x (false,false) (true,false) :=
    ⟨z, by simpa only [updC_idem] using hz⟩
  obtain ⟨u,hu⟩ := and_lift_sub hd hi hi hg hs
  intro h
  apply hu
  change (f (upd x false (upd x false u)) && g (upd x false (upd x false u))) =
    (f (upd x true (upd x false u)) && g (upd x true (upd x false u)))
  rw [updC_idem, updC_idem]
  exact (h u false).trans (h u true).symm

private theorem and_chain_not_triv {m : ℕ} {f g : BF m} (hf : ¬Cst f) (hg : ¬Cst g)
    (hd : ∀ i, IndepOf i f ∨ IndepOf i g) : ¬Triv (fun z => f z && g z) := by
  obtain ⟨x,hx⟩ := exists_dep hf
  obtain ⟨y,hy⟩ := exists_dep hg
  have hxy : x ≠ y := fun he => (hd x).elim hx (fun h => hy (he ▸ h))
  have hdx := and_dep_left hd hx hg
  have hdy : ¬IndepOf y (fun z => f z && g z) := by
    simpa only [Bool.and_comm] using and_dep_left (fun i => (hd i).symm) hy hf
  rintro (⟨b,h⟩ | ⟨p,b,h⟩)
  · exact hdx (by rw [h]; intro _ _; rfl)
  · by_cases hp : p = x
    · exact hdy (by rw [h]; intro z c; simp [upd_ne (hp ▸ hxy)])
    · exact hdx (by rw [h]; intro z c; simp [upd_ne hp])

private theorem and_indep_fixv {m : ℕ} {f : BF m} {v t : Fin m}
    (c : Bool) (h : IndepOf v f) : IndepOf v (fixv t c f) := by
  by_cases he : v = t
  · subst v
    rwa [indep_self_fixv c h]
  · exact indep_fixv he c h

private theorem ch_weight_ge_three {m : ℕ} {f : BF m} {n : ℕ}
    (h : Ch 3 f n 0) (hn : 0 < n) : 3 ≤ n := by
  cases h <;> omega

/-- A conjunction of two nonconstant chains with disjoint essential supports
needs the sum of their weights plus one class. -/
theorem ch_and_lower_disjoint {m : ℕ} : ∀ (k : ℕ) (S : Finset (BF m)), N S ≤ k → SL S →
    ∀ (f g : BF m) (a b p q : ℕ), Ch 3 f a p → Ch 3 g b q →
      ¬Cst f → ¬Cst g → IsWire S (fun z => f z && g z) →
      (∀ t, IndepOf t f ∨ IndepOf t g) → a+b+1 ≤ N S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk hS f g a b p q hf hg hfC hgC hw hd
    have ht := and_chain_not_triv hfC hgC hd
    have hm := hw.resolve_left (fun h => ht (atom_triv h))
    have fixed (t : Fin m) (c : Bool) :
        IsWire (S.image (precomp (upd t c))) (fun z => fixv t c f z && fixv t c g z) :=
      isWire_cmp _ (upd_atom t c) hw
    have litKill (u v : BF m) (b q : ℕ) (hc : Ch 3 v b q)
        (hU : ¬Cst u) (hV : ¬Cst v) (htr : Triv u)
        (hD : ∀ t, IndepOf t u ∨ IndepOf t v)
        (hW : IsWire S (fun z => u z && v z)) : b+1 ≤ N S := by
      rcases htr with h | ⟨t,s,he⟩
      · exact (hU h).elim
      let c := !s
      have hdep : ¬IndepOf t u := by
        intro h
        have hh := h (fun _ => false) true
        rw [he] at hh
        simp only [upd_same] at hh
        cases s <;> contradiction
      have hI := (hD t).resolve_left hdep
      have hNT := and_chain_not_triv hU hV hD
      have hmem := hW.resolve_left (fun h => hNT (atom_triv h))
      have hl := kill_one hS t c ⟨_,hmem,hNT,and_dep_left hD hdep hV⟩
      have hW' := isWire_cmp _ (upd_atom t c) hW
      have he' : precomp (upd t c) (fun z => u z && v z) = v := by
        funext z
        change (u (upd t c z) && v (upd t c z)) = v z
        rw [he, hI]
        simp [c]
      rw [he'] at hW'
      have := ch_lower _ _ le_rfl (sl_cmp _ (upd_atom t c) hS) _ _ _ hc hW'
      omega
    by_cases ha : a = 0
    · have := litKill f g b q hg hfC hgC (hf.zero_triv (by decide) ha) hd hw
      omega
    by_cases hb : b = 0
    · have hW : IsWire S (fun z => g z && f z) := by simpa only [Bool.and_comm] using hw
      have := litKill g f a p hf hgC hfC (hg.zero_triv (by decide) hb)
        (fun i => (hd i).symm) hW
      omega
    have step (t : Fin m) (c : Bool) (loss a' b' p' q' : ℕ)
        (hp : 1 ≤ loss) (hl : N (S.image (precomp (upd t c))) + loss ≤ N S)
        (hfc : Ch 3 (fixv t c f) a' p') (hgc : Ch 3 (fixv t c g) b' q')
        (hfC' : ¬Cst (fixv t c f)) (hgC' : ¬Cst (fixv t c g))
        (hcost : a+b ≤ a'+b'+loss) : a+b+1 ≤ N S := by
      have hrec := ih _ (by omega) _ le_rfl (sl_cmp _ (upd_atom t c) hS)
        _ _ _ _ _ _ hfc hgc hfC' hgC' (fixed t c)
        (fun i => (hd i).imp (and_indep_fixv c) (and_indep_fixv c))
      omega
    by_cases hp : 1 ≤ p
    · obtain ⟨t,c,a',p',hdep,hc,he,hC⟩ := hf.remove_single (by decide) hp
      have hI := (hd t).resolve_left hdep
      exact step t c 1 a' b p' q le_rfl
        (kill_one hS t c ⟨_,hm,ht,and_dep_left hd hdep hgC⟩)
        hc (by rwa [indep_self_fixv c hI]) hC (by rwa [indep_self_fixv c hI]) (by omega)
    by_cases hq : 1 ≤ q
    · obtain ⟨t,c,b',q',hdep,hc,he,hC⟩ := hg.remove_single (by decide) hq
      have hI := (hd t).resolve_right hdep
      have hD : ¬IndepOf t (fun z => f z && g z) := by
        simpa only [Bool.and_comm] using and_dep_left (fun i => (hd i).symm) hdep hfC
      exact step t c 1 a b' p q' le_rfl (kill_one hS t c ⟨_,hm,ht,hD⟩)
        (by rwa [indep_self_fixv c hI]) hc (by rwa [indep_self_fixv c hI]) hC (by omega)
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    have hf0 := hp0 ▸ hf
    have hg0 := hq0 ▸ hg
    have ha3 := ch_weight_ge_three hf0 (by omega)
    have hb3 := ch_weight_ge_three hg0 (by omega)
    obtain ⟨x,y,hxy,G,hGM,hGT,hcase⟩ := dichotomy hS hm ht
    rcases hcase with ⟨t,_,hl⟩ | hfac
    · rcases hd t with hI | hI
      · obtain ⟨c,b',q',hc,he,_⟩ := hg.restrict (by decide : 2 ≤ 3) t
        exact step t c 2 a b' p q' (by decide) (hl c)
          (by rwa [indep_self_fixv c hI]) hc (by rwa [indep_self_fixv c hI])
          (fun h => hc.not_triv (by decide) (by omega) (.inl h)) (by omega)
      · obtain ⟨c,a',p',hc,he,_⟩ := hf.restrict (by decide : 2 ≤ 3) t
        exact step t c 2 a' b p' q (by decide) (hl c)
          hc (by rwa [indep_self_fixv c hI])
          (fun h => hc.not_triv (by decide) (by omega) (.inl h))
          (by rwa [indep_self_fixv c hI]) (by omega)
    · have unused (t : Fin m)
          (hdep : ¬IndepOf t (fun z : Fin m → Bool => G (z x) (z y)))
          (hfi : IndepOf t f) (hgi : IndepOf t g) : a+b+1 ≤ N S := by
        have hF := indep_self_fixv false hfi
        have hG := indep_self_fixv false hgi
        exact step t false 1 a b p q le_rfl (kill_one hS t false ⟨_,hGM,hGT,hdep⟩)
          (by rwa [hF]) (by rwa [hG]) (by rwa [hF]) (by rwa [hG]) (by omega)
      by_cases hxf : IndepOf x f
      · by_cases hxg : IndepOf x g
        · exact unused x (gate_dep_x hxy G hGT) hxf hxg
        · by_cases hyf : IndepOf y f
          · by_cases hyg : IndepOf y g
            · exact unused y (gate_dep_y hxy G hGT) hyf hyg
            · obtain ⟨p₁,p₂,p₃,h12,h13,h23⟩ :=
                hg.threeSub (by decide) hq0 (by omega) x y hxy hxg hyg
              have lift {u v} (h : Sub g x y u v) : Sub (fun z => f z && g z) x y u v := by
                simpa only [Bool.and_comm] using and_lift_sub (fun i => (hd i).symm) hxf hyf hfC h
              exact (not_fac_of_threeSub hxy G
                ⟨p₁,p₂,p₃,lift h12,lift h13,lift h23⟩ (hfac _ hm ht)).elim
          · have hh := and_ch_threeSub_mixed hg0 hf0 (by omega) (by omega)
              (fun i => (hd i).symm) hxy hxg hyf
            exact (not_fac_of_threeSub hxy G
              (by simpa only [Bool.and_comm] using hh) (hfac _ hm ht)).elim
      · have hxg := (hd x).resolve_left hxf
        by_cases hyg : IndepOf y g
        · by_cases hyf : IndepOf y f
          · exact unused y (gate_dep_y hxy G hGT) hyf hyg
          · obtain ⟨p₁,p₂,p₃,h12,h13,h23⟩ :=
              hf.threeSub (by decide) hp0 (by omega) x y hxy hxf hyf
            exact (not_fac_of_threeSub hxy G
              ⟨p₁,p₂,p₃,and_lift_sub hd hxg hyg hgC h12,
                and_lift_sub hd hxg hyg hgC h13,and_lift_sub hd hxg hyg hgC h23⟩
              (hfac _ hm ht)).elim
        · exact (not_fac_of_threeSub hxy G
            (and_ch_threeSub_mixed hf0 hg0 (by omega) (by omega) hd hxy hxf hyg)
            (hfac _ hm ht)).elim

end SortVsCheck
