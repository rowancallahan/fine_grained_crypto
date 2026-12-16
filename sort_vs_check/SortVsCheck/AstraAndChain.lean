module

public import SortVsCheck.CmpB2Slope3

@[expose] public section

namespace SortVsCheck
open scoped Classical
open Cslib.Circuits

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

/-- The conjunction of the indicated finite family of Boolean functions. -/
noncomputable def chainConj {m : ℕ} {ι : Type*} (J : Finset ι) (f : ι → BF m) : BF m :=
  fun z => decide (∀ i ∈ J, f i z = true)

/-- A local cofactor witness extends to a disjoint conjunction by making every
omitted factor true. The omitted factors must ignore both fixed coordinates. -/
theorem chainConj_lift_sub {m : ℕ} {ι : Type*} {I J : Finset ι} (hIJ : I ⊆ J)
    {f : ι → BF m} (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∀ t, IndepOf t (f i) ∨ IndepOf t (f j))
    {x y : Fin m} (hrest : ∀ i ∈ J, i ∉ I →
      IndepOf x (f i) ∧ IndepOf y (f i) ∧ ∃ z, f i z = true)
    {p q : Bool × Bool} (hs : Sub (chainConj I f) x y p q) :
    Sub (chainConj J f) x y p q := by
  obtain ⟨u, hu⟩ := hs
  classical
  let row (i : ι) : Fin m → Bool :=
    if hi : i ∈ J ∧ i ∉ I then Classical.choose (hrest i hi.1 hi.2).2.2 else u
  let z : Fin m → Bool := fun t =>
    if h : ∃ i ∈ J, ¬IndepOf t (f i) then row (Classical.choose h) t else false
  have agree (i : ι) (hi : i ∈ J) (t : Fin m) (ht : ¬IndepOf t (f i)) :
      z t = row i t := by
    have hex : ∃ j ∈ J, ¬IndepOf t (f j) := ⟨i,hi,ht⟩
    have hs := Classical.choose_spec hex
    have he : Classical.choose hex = i := by
      by_contra hn
      exact (hd _ hs.1 i hi hn t).elim hs.2 ht
    simp [z,hex,he]
  have eval (i : ι) (hi : i ∈ J) (a b : Bool) :
      f i (upd x a (upd y b z)) = f i (upd x a (upd y b (row i))) := by
    let K := (Finset.univ : Finset (Fin m)).filter (fun t => IndepOf t (f i))
    apply indepSet_congr K (fun t ht => (Finset.mem_filter.mp ht).2)
    intro t ht
    have hdep : ¬IndepOf t (f i) := fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    by_cases hx : t = x
    · subst t; simp
    · by_cases hy : t = y
      · subst t; simp [upd_ne hx]
      · simp [upd_ne hx,upd_ne hy,agree i hi t hdep]
  have same (a b : Bool) :
      chainConj J f (upd x a (upd y b z)) = chainConj I f (upd x a (upd y b u)) := by
    apply decide_eq_decide.mpr
    constructor
    · intro h i hi
      have he := eval i (hIJ hi) a b
      simpa [row,hi] using he.symm.trans (h i (hIJ hi))
    · intro h i hi
      rw [eval i hi]
      by_cases hI : i ∈ I
      · simpa [row,hI] using h i hI
      · obtain ⟨hx,hy,hw⟩ := hrest i hi hI
        rw [hx,hy]
        simpa [row,hi,hI] using Classical.choose_spec hw
  exact ⟨z, by rwa [same,same]⟩

/-- Three distinct subfunctions of a subfamily survive adjoining disjoint,
accepting factors that ignore the two fixed inputs. -/
theorem chainConj_lift_threeSub {m : ℕ} {ι : Type*} {I J : Finset ι} (hIJ : I ⊆ J)
    {f : ι → BF m} (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∀ t, IndepOf t (f i) ∨ IndepOf t (f j))
    {x y : Fin m} (hrest : ∀ i ∈ J, i ∉ I →
      IndepOf x (f i) ∧ IndepOf y (f i) ∧ ∃ z, f i z = true)
    (hs : ThreeSub (chainConj I f) x y) : ThreeSub (chainConj J f) x y := by
  obtain ⟨p,q,r,hpq,hpr,hqr⟩ := hs
  exact ⟨p,q,r,chainConj_lift_sub hIJ hd hrest hpq,
    chainConj_lift_sub hIJ hd hrest hpr,chainConj_lift_sub hIJ hd hrest hqr⟩

/-- A mixed pair of essential inputs to pair-only chains gives three
subfunctions even after adjoining the rest of a disjoint family. -/
theorem chainConj_threeSub_mixed {m : ℕ} {ι : Type*} {J : Finset ι}
    {f : ι → BF m} {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j)
    {a b : ℕ} (hfi : Ch 3 (f i) a 0) (hfj : Ch 3 (f j) b 0)
    (ha : 0 < a) (hb : 0 < b)
    (hd : ∀ r ∈ J, ∀ s ∈ J, r ≠ s →
      ∀ t, IndepOf t (f r) ∨ IndepOf t (f s))
    (haccept : ∀ r ∈ J, ∃ z, f r z = true)
    {x y : Fin m} (hxy : x ≠ y) (hx : ¬IndepOf x (f i)) (hy : ¬IndepOf y (f j)) :
    ThreeSub (chainConj J f) x y := by
  classical
  have he : chainConj {i,j} f = fun z => f i z && f j z := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [chainConj]
  have hsub : ({i,j} : Finset ι) ⊆ J := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hi
    · exact hj
  apply chainConj_lift_threeSub hsub hd
  · intro r hr hrest
    have hri : r ≠ i := fun h => hrest (by simp [h])
    have hrj : r ≠ j := fun h => hrest (by simp [h])
    exact ⟨(hd r hr i hi hri x).resolve_right hx,
      (hd r hr j hj hrj y).resolve_right hy, haccept r hr⟩
  · rw [he]
    exact and_ch_threeSub_mixed hfi hfj ha hb (hd i hi j hj hij) hxy hx hy

/-- Essential inputs of a factor stay essential in the disjoint conjunction. -/
theorem chainConj_dep_of_factor {m : ℕ} {ι : Type*} {J : Finset ι}
    {f : ι → BF m} (hd : ∀ r ∈ J, ∀ s ∈ J, r ≠ s →
      ∀ t, IndepOf t (f r) ∨ IndepOf t (f s))
    (ha : ∀ r ∈ J, ∃ z, f r z = true)
    {i : ι} (hi : i ∈ J) {x : Fin m} (hx : ¬IndepOf x (f i)) :
    ¬IndepOf x (chainConj J f) := by
  classical
  obtain ⟨z,hz⟩ := exists_flip hx
  have he : chainConj {i} f = f i := by
    funext v
    apply Bool.eq_iff_iff.mpr
    simp [chainConj]
  have hs : Sub (chainConj {i} f) x x (false,false) (true,false) := by
    rw [he]
    exact ⟨z, by simpa only [updC_idem] using hz⟩
  have hsub : ({i} : Finset ι) ⊆ J := by simpa using hi
  obtain ⟨u,hu⟩ := chainConj_lift_sub hsub hd (by
    intro r hr hri
    have hn : r ≠ i := by simpa using hri
    have hI := (hd r hr i hi hn x).resolve_right hx
    exact ⟨hI,hI,ha r hr⟩) hs
  intro h
  apply hu
  exact (h _ false).trans (h _ true).symm

/-- A mixed or same-factor pair of essential inputs exposes three subfunctions
when all factors are positive pair-only chains with disjoint supports. -/
theorem chainConj_threeSub_essential_pair {m : ℕ} {ι : Type*} {J : Finset ι}
    {f : ι → BF m} {a : ι → ℕ}
    (hc : ∀ i ∈ J, Ch 3 (f i) (a i) 0) (ha : ∀ i ∈ J, 0 < a i)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∀ t, IndepOf t (f i) ∨ IndepOf t (f j))
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J)
    {x y : Fin m} (hxy : x ≠ y) (hx : ¬IndepOf x (f i)) (hy : ¬IndepOf y (f j)) :
    ThreeSub (chainConj J f) x y := by
  classical
  have accept (r : ι) (hr : r ∈ J) : ∃ z, f r z = true :=
    exists_val (fun h => (hc r hr).not_triv (by decide) (ha r hr) (.inl h)) true
  by_cases he : i = j
  · subst j
    have hsub : ({i} : Finset ι) ⊆ J := by simpa using hi
    apply chainConj_lift_threeSub hsub hd
    · intro r hr hri
      have hn : r ≠ i := by simpa using hri
      exact ⟨(hd r hr i hi hn x).resolve_right hx,
        (hd r hr i hi hn y).resolve_right hy,accept r hr⟩
    · have hsingle : chainConj {i} f = f i := by
        funext v
        apply Bool.eq_iff_iff.mpr
        simp [chainConj]
      rw [hsingle]
      exact (hc i hi).threeSub (by decide) rfl (ha i hi) x y hxy hx hy
  · exact chainConj_threeSub_mixed hi hj he (hc i hi) (hc j hj) (ha i hi) (ha j hj)
      hd accept hxy hx hy

/-- Two nonconstant factors already make a disjoint conjunction nontrivial,
provided every other factor admits an accepting row. -/
theorem chainConj_not_triv_of_factors {m : ℕ} {ι : Type*} {J : Finset ι}
    {f : ι → BF m} (hd : ∀ r ∈ J, ∀ s ∈ J, r ≠ s →
      ∀ t, IndepOf t (f r) ∨ IndepOf t (f s))
    (ha : ∀ r ∈ J, ∃ z, f r z = true)
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j)
    (hfi : ¬Cst (f i)) (hfj : ¬Cst (f j)) : ¬Triv (chainConj J f) := by
  obtain ⟨x,hx⟩ := exists_dep hfi
  obtain ⟨y,hy⟩ := exists_dep hfj
  have hxy : x ≠ y := fun he => (hd i hi j hj hij x).elim hx (fun h => hy (he ▸ h))
  have hdx := chainConj_dep_of_factor hd ha hi hx
  have hdy := chainConj_dep_of_factor hd ha hj hy
  rintro (⟨b,h⟩ | ⟨p,b,h⟩)
  · exact hdx (by rw [h]; intro _ _; rfl)
  · by_cases hp : p = x
    · exact hdy (by rw [h]; intro z c; simp [upd_ne (hp ▸ hxy)])
    · exact hdx (by rw [h]; intro z c; simp [upd_ne hp])

/-- Fixing a circuit input commutes with a finite conjunction. -/
theorem chainConj_fixv {m : ℕ} {ι : Type*} (J : Finset ι) (f : ι → BF m)
    (t : Fin m) (c : Bool) :
    fixv t c (chainConj J f) = chainConj J (fun i => fixv t c (f i)) := rfl

/-- A nonconstant zero-weight factor can be removed by setting its literal
to true. This loses a class and leaves all other factors unchanged. -/
theorem chainConj_remove_literal {m : ℕ} {ι : Type*} [DecidableEq ι]
    {J : Finset ι} {f : ι → BF m} {S : Finset (BF m)} (hS : SL S)
    (hW : IsWire S (chainConj J f))
    (hd : ∀ r ∈ J, ∀ s ∈ J, r ≠ s →
      ∀ t, IndepOf t (f r) ∨ IndepOf t (f s))
    (hC : ∀ i ∈ J, ¬Cst (f i))
    {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j)
    (htr : Triv (f i)) :
    ∃ (t : Fin m) (c : Bool),
      N (S.image (precomp (upd t c))) + 1 ≤ N S ∧
      fixv t c (chainConj J f) = chainConj (J.erase i) f := by
  have ha (r : ι) (hr : r ∈ J) : ∃ z, f r z = true := exists_val (hC r hr) true
  rcases htr with h | ⟨t,s,he⟩
  · exact (hC i hi h).elim
  let c := !s
  have hdep : ¬IndepOf t (f i) := by
    intro h
    have hh := h (fun _ => false) true
    rw [he] at hh
    simp only [upd_same] at hh
    cases s <;> contradiction
  have ht := chainConj_not_triv_of_factors hd ha hi hj hij (hC i hi) (hC j hj)
  have hmem := hW.resolve_left (fun h => ht (atom_triv h))
  refine ⟨t,c,kill_one hS t c ⟨_,hmem,ht,chainConj_dep_of_factor hd ha hi hdep⟩,?_⟩
  have hlit (z : Fin m → Bool) : fixv t c (f i) z = true := by
    change f i (upd t c z) = true
    rw [he]
    simp [c]
  have hind (r : ι) (hr : r ∈ J.erase i) : IndepOf t (f r) :=
    (hd r (Finset.mem_of_mem_erase hr) i hi (Finset.ne_of_mem_erase hr) t).resolve_right hdep
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [fixv, precomp, chainConj, decide_eq_true_eq]
  constructor
  · intro h r hr
    rw [← hind r hr z c]
    exact h r (Finset.mem_of_mem_erase hr)
  · intro h r hr
    by_cases heq : r = i
    · subst r
      exact hlit z
    · rw [hind r (Finset.mem_erase.mpr ⟨heq,hr⟩)]
      exact h r (Finset.mem_erase.mpr ⟨heq,hr⟩)

/-- Erasing a zero-weight factor decreases the weight-plus-count sum by one. -/
theorem chain_budget_erase_zero {ι : Type*} [DecidableEq ι] {J : Finset ι}
    (a : ι → ℕ) {i : ι} (hi : i ∈ J) (ha : a i = 0) :
    (∑ j ∈ J.erase i, (a j + 1)) + 1 = ∑ j ∈ J, (a j + 1) := by
  simpa [ha] using Finset.sum_erase_add J (fun j => a j + 1) hi

/-- Finite disjoint conjunction bound in the weight-plus-count form. -/
theorem ch_and_family_lower {m : ℕ} {ι : Type*} :
    ∀ (k : ℕ) (S : Finset (BF m)), N S ≤ k → SL S →
    ∀ (J : Finset ι) (f : ι → BF m) (a p : ι → ℕ),
      (∀ i ∈ J, Ch 3 (f i) (a i) (p i)) → (∀ i ∈ J, ¬Cst (f i)) →
      IsWire S (chainConj J f) →
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ t, IndepOf t (f i) ∨ IndepOf t (f j)) →
      (∑ i ∈ J, (a i + 1)) ≤ N S + 1 := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk hS J f a p hc hC hw hd
    by_cases hcard : J.card ≤ 1
    · by_cases he : J = ∅
      · simp [he]
      · have h1 : J.card = 1 := by
          have := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp he)
          omega
        obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
        have heq : chainConj {i} f = f i := by
          funext z
          apply Bool.eq_iff_iff.mpr
          simp [chainConj]
        rw [heq] at hw
        simpa only [Finset.sum_singleton, Nat.add_le_add_iff_right] using
          ch_lower k S hk hS _ _ _ (hc i (by simp)) hw
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
    have accept (r) (hr : r ∈ J) := exists_val (hC r hr) true
    have ht := chainConj_not_triv_of_factors hd accept hi hj hij (hC i hi) (hC j hj)
    have hm := hw.resolve_left (fun h => ht (atom_triv h))
    by_cases hz : ∃ r ∈ J, a r = 0
    · obtain ⟨r,hr,hzero⟩ := hz
      have ex : ∃ s ∈ J, r ≠ s := by
        by_cases h : r = i
        · exact ⟨j,hj,fun hrj => hij (h.symm.trans hrj)⟩
        · exact ⟨i,hi,h⟩
      obtain ⟨s,hs,hrs⟩ := ex
      obtain ⟨t,c,hl,he⟩ := chainConj_remove_literal hS hw hd hC hr hs hrs
        ((hc r hr).zero_triv (by decide) hzero)
      have hW := isWire_cmp _ (upd_atom t c) hw
      rw [show precomp (upd t c) (chainConj J f) = _ from he] at hW
      have hrec := ih _ (by omega) _ le_rfl (sl_cmp _ (upd_atom t c) hS)
        (J.erase r) f a p (fun i hi => hc i (Finset.mem_of_mem_erase hi))
        (fun i hi => hC i (Finset.mem_of_mem_erase hi)) hW
        (fun i hi j hj => hd i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj))
      have hs := chain_budget_erase_zero a hr hzero
      omega
    have positive (i) (hi : i ∈ J) : 0 < a i := by
      by_contra h
      exact hz ⟨i,hi,by omega⟩
    have step (t : Fin m) (c : Bool) (l : ℕ) (a' p' : ι → ℕ)
        (hp : 1 ≤ l) (hl : N (S.image (precomp (upd t c))) + l ≤ N S)
        (hc' : ∀ i ∈ J, Ch 3 (fixv t c (f i)) (a' i) (p' i))
        (hC' : ∀ i ∈ J, ¬Cst (fixv t c (f i)))
        (hcost : (∑ i ∈ J, (a i+1)) ≤ (∑ i ∈ J, (a' i+1)) + l) :
        (∑ i ∈ J, (a i+1)) ≤ N S+1 := by
      have hW := isWire_cmp _ (upd_atom t c) hw
      rw [show precomp (upd t c) (chainConj J f) = _ from chainConj_fixv J f t c] at hW
      have hrec := ih _ (by omega) _ le_rfl (sl_cmp _ (upd_atom t c) hS)
        J _ a' p' hc' hC' hW
        (fun i hi j hj hn t' => (hd i hi j hj hn t').imp (and_indep_fixv c) (and_indep_fixv c))
      omega
    have one (r : ι) (hr : r ∈ J) (t : Fin m) (c : Bool) (l ar pr : ℕ)
        (hp : 1 ≤ l) (hl : N (S.image (precomp (upd t c))) + l ≤ N S)
        (hdep : ¬IndepOf t (f r)) (hrc : Ch 3 (fixv t c (f r)) ar pr)
        (hrC : ¬Cst (fixv t c (f r))) (hcost : a r ≤ ar+l) :
        (∑ i ∈ J, (a i+1)) ≤ N S+1 := by
      have hkeep (i) (hi : i ∈ J) (he : i ≠ r) : fixv t c (f i) = f i :=
        indep_self_fixv c ((hd i hi r hr he t).resolve_right hdep)
      apply step t c l (Function.update a r ar) (Function.update p r pr) hp hl
      · intro i hi
        by_cases he : i = r
        · subst i; simpa using hrc
        · simpa [Function.update_of_ne he, hkeep i hi he] using hc i hi
      · intro i hi
        by_cases he : i = r
        · subst i; exact hrC
        · simpa only [hkeep i hi he] using hC i hi
      · have he : (fun i => Function.update a r ar i + 1) =
            Function.update (fun i => a i+1) r (ar+1) := by
          funext i
          by_cases h : i = r <;> simp [h]
        rw [he, Finset.sum_update_of_mem hr, Finset.sdiff_singleton_eq_erase]
        have hs := Finset.sum_erase_add J (fun i => a i+1) hr
        omega
    by_cases hs : ∃ r ∈ J, 1 ≤ p r
    · obtain ⟨r,hr,hs⟩ := hs
      obtain ⟨t,c,ar,pr,hdep,hrc,he,hrC⟩ := (hc r hr).remove_single (by decide) hs
      exact one r hr t c 1 ar pr le_rfl
        (kill_one hS t c ⟨_,hm,ht,chainConj_dep_of_factor hd accept hr hdep⟩)
        hdep hrc hrC (by omega)
    have pairOnly (r) (hr : r ∈ J) : Ch 3 (f r) (a r) 0 := by
      have hp : p r = 0 := by
        by_contra hp
        exact hs ⟨r,hr,by omega⟩
      simpa only [hp] using hc r hr
    have unused (t : Fin m) (c : Bool) (l : ℕ) (hp : 1 ≤ l)
        (hl : N (S.image (precomp (upd t c))) + l ≤ N S)
        (hI : ∀ r ∈ J, IndepOf t (f r)) : (∑ i ∈ J, (a i+1)) ≤ N S+1 :=
      step t c l a p hp hl
        (fun r hr => by rw [indep_self_fixv c (hI r hr)]; exact hc r hr)
        (fun r hr => by rw [indep_self_fixv c (hI r hr)]; exact hC r hr) (by omega)
    obtain ⟨x,y,hxy,G,hGM,hGT,hcase⟩ := dichotomy hS hm ht
    rcases hcase with ⟨t,_,hl⟩ | hfac
    · by_cases he : ∃ r ∈ J, ¬IndepOf t (f r)
      · obtain ⟨r,hr,hdep⟩ := he
        obtain ⟨c,ar,pr,hrc,hrw,_⟩ := (hc r hr).restrict (by decide : 2 ≤ 3) t
        have h3 := ch_weight_ge_three (pairOnly r hr) (positive r hr)
        exact one r hr t c 2 ar pr (by decide) (hl c) hdep hrc
          (fun he => hrc.not_triv (by decide) (by omega) (.inl he)) (by omega)
      · exact unused t false 2 (by decide) (hl false) (fun r hr => by
          by_contra h; exact he ⟨r,hr,h⟩)
    · by_cases hx : ∃ r ∈ J, ¬IndepOf x (f r)
      · by_cases hy : ∃ s ∈ J, ¬IndepOf y (f s)
        · obtain ⟨r,hr,hxr⟩ := hx
          obtain ⟨s,hs,hys⟩ := hy
          exact (not_fac_of_threeSub hxy G
            (chainConj_threeSub_essential_pair pairOnly positive hd hr hs hxy hxr hys)
            (hfac _ hm ht)).elim
        · exact unused y false 1 le_rfl
            (kill_one hS y false ⟨_,hGM,hGT,gate_dep_y hxy G hGT⟩)
            (fun r hr => by by_contra h; exact hy ⟨r,hr,h⟩)
      · exact unused x false 1 le_rfl
          (kill_one hS x false ⟨_,hGM,hGT,gate_dep_x hxy G hGT⟩)
          (fun r hr => by by_contra h; exact hx ⟨r,hr,h⟩)

/-- A nonempty family of disjoint nonconstant chains costs its total weight
plus the number of factors minus one to conjoin. -/
theorem ch_and_family_lower_sum {m : ℕ} {ι : Type*} {S : Finset (BF m)} (hS : SL S)
    {J : Finset ι} (hJ : J.Nonempty) {f : ι → BF m} {a p : ι → ℕ}
    (hc : ∀ i ∈ J, Ch 3 (f i) (a i) (p i)) (hC : ∀ i ∈ J, ¬Cst (f i))
    (hw : IsWire S (chainConj J f))
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ t, IndepOf t (f i) ∨ IndepOf t (f j)) :
    (∑ i ∈ J, a i) + (J.card - 1) ≤ N S := by
  have h := ch_and_family_lower _ S le_rfl hS J f a p hc hC hw hd
  have hp := Finset.card_pos.mpr hJ
  simp [Finset.sum_add_distrib] at h
  omega

/-- Independent comparisons of widths `u i + 1` contribute their full chain
weights to the conjunction, together with one class per conjunction link. -/
theorem independent_LEG_conj_lower {m : ℕ} {ι : Type*}
    {J : Finset ι} (hJ : J.Nonempty) (u : ι → ℕ)
    (coord : (i : ι) → Bool × Fin (u i + 1) → Fin m)
    (hinj : ∀ i ∈ J, Function.Injective (coord i))
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∀ a b, coord i a ≠ coord j b)
    {S : Finset (BF m)} (hS : SL S)
    (hW : IsWire S (chainConj J (fun i =>
      LEG (fun l => coord i (false,l)) (fun l => coord i (true,l))))) :
    (∑ i ∈ J, (3 * (u i + 1) - 2)) + (J.card - 1) ≤ N S := by
  let f := fun i => LEG (fun l => coord i (false,l)) (fun l => coord i (true,l))
  have ch (i) (hi : i ∈ J) : Ch 3 (f i) (3 * u i + 1) 1 :=
    ch_LEG (by decide) (u i) _ _
      (fun _ _ h => congrArg Prod.snd (hinj i hi h))
      (fun _ _ h => congrArg Prod.snd (hinj i hi h))
      (fun _ _ h => (by decide : false ≠ true) (congrArg Prod.fst (hinj i hi h)))
  have hd (i) (hi : i ∈ J) (j) (hj : j ∈ J) (hij : i ≠ j) (t : Fin m) :
      IndepOf t (f i) ∨ IndepOf t (f j) := by
    by_cases ht : ∃ a, t = coord i a
    · obtain ⟨a,rfl⟩ := ht
      exact Or.inr (LEG_indep (fun l h => hdisj i hi j hj hij a (false,l) h.symm)
        (fun l h => hdisj i hi j hj hij a (true,l) h.symm))
    · exact Or.inl (LEG_indep (fun l h => ht ⟨(false,l),h.symm⟩)
        (fun l h => ht ⟨(true,l),h.symm⟩))
  have hlo := ch_and_family_lower_sum hS hJ ch
    (fun i hi h => (ch i hi).not_triv (by decide) (by omega) (.inl h)) hW hd
  have he (i : ι) : 3 * (u i + 1) - 2 = 3 * u i + 1 := by omega
  simpa only [he] using hlo

/-- Circuit-level form of the conjunction bound for independent comparisons. -/
theorem independent_LEG_conj_size_ge {m : ℕ} {ι : Type*}
    {J : Finset ι} (hJ : J.Nonempty) (u : ι → ℕ)
    (coord : (i : ι) → Bool × Fin (u i + 1) → Fin m)
    (hinj : ∀ i ∈ J, Function.Injective (coord i))
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      ∀ a b, coord i a ≠ coord j b)
    (C : Circuit (fullSignature 2 Bool) m 1)
    (hC : ∀ z, C.eval B2 z 0 = chainConj J (fun i =>
      LEG (fun l => coord i (false,l)) (fun l => coord i (true,l))) z) :
    (∑ i ∈ J, (3 * (u i + 1) - 2)) + (J.card - 1) ≤ C.size := by
  let S := gateSet C.program B2
  have hS : SL S := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hw : IsWire S (chainConj J (fun i =>
      LEG (fun l => coord i (false,l)) (fun l => coord i (true,l)))) := by
    rw [← funext hC]
    exact isWire_wireFunction _ _ _
  exact (independent_LEG_conj_lower hJ u coord hinj hdisj hS hw).trans
    ((N_le_card S).trans (by simpa [S, gateSet] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size))))))

end SortVsCheck
