module

public import SortVsCheck.Cell33ThetaN

/-!
# Cell `(3, w)` THETA, part O: THETA0 with an XOR-type first top output

`theta0_xor_eight`: in THETA0, if the first top output has an XOR-type gate, some `c` makes eight
indices non-new under `Z(0,c)` (`data/cell33/EIGHT.md` section 9, independently refereed).
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ} (T : Tc m)

/-- **Lemma O, XOR type**: the gate of `i` is XOR-type. -/
theorem lemmaOx {i : ℕ} (hi : i < T.n) (hc : ∀ c z, T.g i (Zc T.Tt c z) = c)
    (hx : ∃ k, ∀ a b, T.op i a b = xor (xor a b) k)
    (hnl : ∀ p ∈ T.Tt, ∀ b, T.U i ≠ lit p b ∧ T.V i ≠ lit p b) :
    LemOB T i := by
  have hg := T.gate i hi
  have hwU := T.wU i hi
  have hwV := T.wV i hi
  have cU := wclass T hnl (Or.inl rfl) hwU
  have cV := wclass T hnl (Or.inr rfl) hwV
  obtain ⟨k, hk⟩ := hx
  have gx : ∀ z, T.g i z = xor (xor (T.U i z) (T.V i z)) k := by
    intro z; rw [hg]; exact hk _ _
  have rel : ∀ c z, T.U i (Zc T.Tt c z) = xor (xor k c) (T.V i (Zc T.Tt c z)) := by
    intro c z
    have := hc c z
    rw [gx] at this
    revert this
    generalize T.U i (Zc T.Tt c z) = a
    generalize T.V i (Zc T.Tt c z) = b
    cases a <;> cases b <;> cases k <;> cases c <;> simp
  have rel' : ∀ c z, T.V i (Zc T.Tt c z) = xor (xor k c) (T.U i (Zc T.Tt c z)) := by
    intro c z
    have := rel c z
    revert this
    generalize T.U i (Zc T.Tt c z) = a
    generalize T.V i (Zc T.Tt c z) = b
    cases a <;> cases b <;> cases k <;> cases c <;> simp
  -- a low literal `W` and a member `g j`
  have mkB_lit : ∀ (W : BF m) (p : Fin m), p ∉ T.Tt → ∀ (b : Bool) (j : ℕ), j < i →
      W = lit p b → (∀ z, T.g i z = xor (T.g j z) (xor k (W z))) →
      (∀ c z, T.g j (Zc T.Tt c z) = xor (xor k c) (W (Zc T.Tt c z))) → LemOB T i := by
    intro W p hp b j hj hW hgW hrel
    subst hW
    refine ⟨j, hj, lit p b, k, hgW, Or.inl ⟨p, hp, b, rfl⟩, ?_, ?_⟩
    · intro c
      left
      right
      refine ⟨p, xor (xor k c) b, ?_⟩
      funext z
      simp [precomp, hrel, lit, Zc, hp]
    · intro c ⟨κ, hκ⟩
      exfalso
      apply not_constOn_lit hp b (c := c)
      refine ⟨xor (xor k c) κ, fun z => ?_⟩
      have := hrel c z
      rw [hκ] at this
      revert this
      generalize lit p b (Zc T.Tt c z) = a
      cases a <;> cases κ <;> cases k <;> cases c <;> simp
  -- two members, `jv < ju`
  have mkB_mem : ∀ ju jv : ℕ, ju < i → jv < ju →
      (∀ z, T.g i z = xor (T.g ju z) (xor k (T.g jv z))) →
      (∀ c z, T.g ju (Zc T.Tt c z) = xor (xor k c) (T.g jv (Zc T.Tt c z))) → LemOB T i := by
    intro ju jv hju hjv hgW hrel
    refine ⟨ju, hju, T.g jv, k, hgW, Or.inr ⟨jv, hjv, rfl⟩, ?_, ?_⟩
    · intro c
      exact nn_of_rel T.Tt T.toCx hjv (xor k c) (hrel c)
    · intro c ⟨κ, hκ⟩
      refine ⟨jv, hjv, rfl, xor (xor k c) κ, fun z => ?_⟩
      have := hrel c z
      rw [hκ] at this
      revert this
      generalize T.g jv (Zc T.Tt c z) = a
      cases a <;> cases κ <;> cases k <;> cases c <;> simp
  rcases cU with ⟨k0, hk0⟩ | ⟨p, hp, b, hb⟩ | ⟨ju, hju, hUj⟩
  · exfalso
    refine deg_bad T.toCx hi hwV (fun v => xor (xor k0 v) k) ?_
    rw [hg]; funext z; rw [hk]; simp [hk0]
  · rcases cV with ⟨k1, hk1⟩ | ⟨p', hp', b', hb'⟩ | ⟨jv, hjv, hVj⟩
    · exfalso
      refine deg_bad T.toCx hi hwU (fun u => xor (xor u k1) k) ?_
      rw [hg]; funext z; rw [hk]; simp [hk1]
    · exfalso
      by_cases hpp : p = p'
      · subst hpp
        apply T.nt i hi
        have : T.g i = fun _ => xor (xor b b') k := by
          funext z
          rw [gx, hb, hb']
          simp [lit]
          cases b <;> cases b' <;> cases z p <;> simp
        rw [this]; exact Or.inl ⟨_, rfl⟩
      · have r1 := rel false (fun _ => false)
        have r2 := rel false (fun q => decide (q = p))
        rw [hb, hb'] at r1 r2
        simp [lit, Zc, hp, hp', hpp, Ne.symm hpp] at r1 r2
        revert r1 r2
        cases b <;> cases b' <;> cases k <;> simp
    · refine mkB_lit (T.U i) p hp b jv hjv hb ?_ ?_
      · intro z; rw [gx, hVj]
        generalize T.g jv z = a; generalize T.U i z = u
        cases a <;> cases u <;> cases k <;> simp
      · intro c z
        have := rel' c z
        rw [hVj] at this
        exact this
  · rcases cV with ⟨k1, hk1⟩ | ⟨p', hp', b', hb'⟩ | ⟨jv, hjv, hVj⟩
    · exfalso
      refine deg_bad T.toCx hi hwU (fun u => xor (xor u k1) k) ?_
      rw [hg]; funext z; rw [hk]; simp [hk1]
    · refine mkB_lit (T.V i) p' hp' b' ju hju hb' ?_ ?_
      · intro z; rw [gx, hUj]
        generalize T.g ju z = a; generalize T.V i z = u
        cases a <;> cases u <;> cases k <;> simp
      · intro c z
        have := rel c z
        rw [hUj] at this
        exact this
    · have hne : ju ≠ jv := by
        rintro rfl
        refine deg_bad T.toCx hi hwU (fun u => xor (xor u u) k) ?_
        rw [hg]; funext z; simp only [hk, hUj, hVj]
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · -- ju < jv : u = jv
        refine mkB_mem jv ju hjv hlt ?_ ?_
        · intro z; rw [gx, hUj, hVj]
          generalize T.g ju z = a; generalize T.g jv z = u
          cases a <;> cases u <;> cases k <;> simp
        · intro c z
          have := rel' c z
          rw [hUj, hVj] at this
          exact this
      · refine mkB_mem ju jv hju hlt ?_ ?_
        · intro z; rw [gx, hUj, hVj]
          generalize T.g ju z = a; generalize T.g jv z = u
          cases a <;> cases u <;> cases k <;> simp
        · intro c z
          have := rel c z
          rw [hUj, hVj] at this
          exact this


/-- A non-output index constant on `Q_c` yields a usable index, also constant on `Q_c`. -/
theorem good_below' (hH : HSmall T) {c : Bool} {p : ℕ} (hp : p < T.n)
    (hX : ¬IsXf T.Tt (T.g p)) (hc : ConstOn T.Tt c (T.g p)) :
    ∃ e, Good T c e ∧ ConstOn T.Tt c (T.g e) := by
  by_cases hR : IsR T p
  · obtain ⟨j, hj, hcj, hRj, hXj⟩ := lemmaU T hH c p hR hc
    exact ⟨j, ⟨lt_trans hj hp, nn_const T hcj, hXj, hRj⟩, hcj⟩
  · exact ⟨p, ⟨hp, nn_const T hc, hX, hR⟩, hc⟩

/-- The merged input of an XOR-type top output is not a singleton reader. -/
theorem notR_of_out (hH : HSmall T) {i u : ℕ} (hiX : IsXf T.Tt (T.g i)) {W' : BF m} {k' : Bool}
    (hgate : ∀ z, T.g i z = xor (T.g u z) (xor k' (W' z)))
    (hW' : (∃ p, p ∉ T.Tt ∧ ∃ b, W' = lit p b) ∨ ∃ jw < u, W' = T.g jw) : ¬IsR T u := by
  rintro ⟨s, hs, hus⟩
  obtain ⟨Wu, bu, -, hWuI, hgu⟩ := xor_reader T hH hs hus
  have hW'I : IndepOf s W' := by
    rcases hW' with ⟨p, hp, b, rfl⟩ | ⟨jw, hjw, rfl⟩
    · exact indep_lit (fun h => hp (by rw [h]; exact hs)) b
    · exact hus.1.2.2 jw hjw
  exact B5X T hs hiX (indep_xor2 hWuI hW'I hgu hgate)

/-- Two distinct top outputs do not XOR to a top-free function. -/
theorem X_xor_topfree {fa fb F : BF m} (ha : IsXf T.Tt fa) (hb : IsXf T.Tt fb) (hab : fa ≠ fb)
    (hF : ∀ s ∈ T.Tt, IndepOf s F) (h : ∀ z, xor (fa z) (fb z) = F z) : False := by
  obtain ⟨s, t, w, hst, hsw, htw, hTt⟩ := tops3 T.hT
  have hs : s ∈ T.Tt := by rw [hTt]; simp
  have ht : t ∈ T.Tt := by rw [hTt]; simp
  have hw : w ∈ T.Tt := by rw [hTt]; simp
  rw [hTt] at ha hb
  obtain ⟨ka, ha1, ha3, hfa⟩ := X_thr ha
  obtain ⟨kb, hb1, hb3, hfb⟩ := X_thr hb
  have hk : ka ≠ kb := fun e => hab (by rw [hfa, hfb, e])
  have hpt : ∀ j, F (pt s t w (fun _ => false) j) = F (fun _ => false) := by
    intro j; simp only [pt]; rw [hF s hs, hF t ht, hF w hw]
  have e := fun j (hj : j ≤ 3) => h (pt s t w (fun _ => false) j)
  have e0 := e 0 (by omega)
  have e1 := e 1 (by omega)
  have e2 := e 2 (by omega)
  have e3 := e 3 (by omega)
  rw [hfa, hfb, hpt] at e0 e1 e2 e3
  simp only [thr_pt hst hsw htw _ _ _ (by omega : (0 : ℕ) ≤ 3), thr_pt hst hsw htw _ _ _
    (by omega : (1 : ℕ) ≤ 3), thr_pt hst hsw htw _ _ _ (by omega : (2 : ℕ) ≤ 3),
    thr_pt hst hsw htw _ _ _ (by omega : (3 : ℕ) ≤ 3)] at e0 e1 e2 e3
  clear h e hpt
  have hka' : ka = 1 ∨ ka = 2 ∨ ka = 3 := by omega
  have hkb' : kb = 1 ∨ kb = 2 ∨ kb = 3 := by omega
  revert e0 e1 e2 e3
  generalize F (fun _ => false) = v
  rcases hka' with rfl | rfl | rfl <;> rcases hkb' with rfl | rfl | rfl <;> cases v <;> simp_all

/-- An XOR-type top output whose merged input is `u`. -/
def OutW (u i : ℕ) (W : BF m) (k : Bool) : Prop :=
  IsXf T.Tt (T.g i) ∧ (∀ z, T.g i z = xor (T.g u z) (xor k (W z))) ∧
    ((∃ p, p ∉ T.Tt ∧ ∃ b, W = lit p b) ∨ ∃ j < u, W = T.g j)

theorem outW_rel {u ia ib : ℕ} {Wa Wb : BF m} {ka kb : Bool} (ha : OutW T u ia Wa ka)
    (hb : OutW T u ib Wb kb) (c : Bool) (z : Fin m → Bool) :
    Wb (Zc T.Tt c z) = xor (xor ka kb) (Wa (Zc T.Tt c z)) := by
  have e1 := ha.2.1 (Zc T.Tt c z)
  have e2 := hb.2.1 (Zc T.Tt c z)
  rw [ZcX T.hT ha.1] at e1
  rw [ZcX T.hT hb.1] at e2
  revert e1 e2
  cases T.g u (Zc T.Tt c z) <;> cases Wa (Zc T.Tt c z) <;> cases Wb (Zc T.Tt c z) <;>
    cases ka <;> cases kb <;> cases c <;> simp

theorem outW_xor {u ia ib : ℕ} {Wa Wb : BF m} {ka kb : Bool} (ha : OutW T u ia Wa ka)
    (hb : OutW T u ib Wb kb) (z : Fin m → Bool) :
    xor (T.g ia z) (T.g ib z) = xor (Wa z) (xor (xor ka kb) (Wb z)) := by
  rw [ha.2.1, hb.2.1]
  cases T.g u z <;> cases Wa z <;> cases Wb z <;> cases ka <;> cases kb <;> simp

/-- Two member `W`s of distinct outputs cannot both be singleton readers; so one gives a usable
index together with `u`. -/
theorem pair_good (hH : HSmall T) {o u : ℕ} (ho : FirstX T o) (hu : u < o)
    (goodu : ∀ c, Good T c u) {ia ib ja jb : ℕ} {Wa Wb : BF m} {ka kb : Bool}
    (ha : OutW T u ia Wa ka) (hb : OutW T u ib Wb kb) (hab : T.g ia ≠ T.g ib)
    (hja : ja < u) (hjb : jb < u) (hWa : Wa = T.g ja) (hWb : Wb = T.g jb)
    (hna : ∀ c, NonNew T.g (Zc T.Tt c) ja) (hnb : ∀ c, NonNew T.g (Zc T.Tt c) jb) :
    TwoExtra T := by
  have gd : ∀ j, j < u → (∀ c, NonNew T.g (Zc T.Tt c) j) → ¬IsR T j → TwoExtra T :=
    fun j hj hn hR => ⟨false, u, j, by omega, goodu false,
      ⟨lt_trans (lt_trans hj hu) ho.1, hn false, ho.2.2 j (lt_trans hj hu), hR⟩⟩
  by_cases hRa : IsR T ja
  · by_cases hRb : IsR T jb
    · exfalso
      obtain ⟨s, hs, hsa⟩ := hRa
      obtain ⟨t, ht, htb⟩ := hRb
      have hst : s ≠ t := by
        rintro rfl
        have h1 : jb = ja := hsa.2 jb (rd_of_firstDep T.toCx htb.1)
        apply X_xor_topfree T ha.1 hb.1 hab (F := fun _ => xor ka kb) (fun _ _ _ _ => rfl)
        intro y
        rw [outW_xor T ha hb y, hWa, hWb, h1]
        cases T.g ja y <;> cases ka <;> cases kb <;> rfl
      obtain ⟨Va, ba, -, hVa, hga⟩ := xor_reader T hH hs hsa
      obtain ⟨Vb, bb, -, hVb, hgb⟩ := xor_reader T hH ht htb
      refine X_mixed T.hT ha.1 hb.1 hab hs ht hst hVa hVb (xor ba (xor bb (xor ka kb))) ?_
      intro z
      rw [outW_xor T ha hb z, hWa, hWb, hga, hgb]
      cases z s <;> cases z t <;> cases Va z <;> cases Vb z <;> cases ba <;> cases bb <;>
        cases ka <;> cases kb <;> rfl
    · exact gd jb hjb hnb hRb
  · exact gd ja hja hna hRa

theorem lit_topfree {p : Fin m} (hp : p ∉ T.Tt) (b : Bool) : ∀ s ∈ T.Tt, IndepOf s (lit p b) :=
  fun s hs => indep_lit (fun h => hp (by rw [h]; exact hs)) b

/-- The final shape: three outputs `u ⊕ W_k ⊕ const`. -/
theorem final_W (hH : HSmall T) {o u : ℕ} (ho : FirstX T o) (hu : u < o)
    (goodu : ∀ c, Good T c u) {i1 i2 i3 : ℕ} {W1 W2 W3 : BF m} {k1 k2 k3 : Bool}
    (h1 : OutW T u i1 W1 k1) (h2 : OutW T u i2 W2 k2) (h3 : OutW T u i3 W3 k3)
    (d12 : T.g i1 ≠ T.g i2) (d13 : T.g i1 ≠ T.g i3) (d23 : T.g i2 ≠ T.g i3) : TwoExtra T := by
  -- two literals are impossible
  have noLit2 : ∀ {ia ib : ℕ} {Wa Wb : BF m} {ka kb : Bool}, OutW T u ia Wa ka →
      OutW T u ib Wb kb → T.g ia ≠ T.g ib → (∃ p, p ∉ T.Tt ∧ ∃ b, Wa = lit p b) →
      (∃ p, p ∉ T.Tt ∧ ∃ b, Wb = lit p b) → False := by
    intro ia ib Wa Wb ka kb ha hb hab ⟨p, hp, b, hpa⟩ ⟨p', hp', b', hpb⟩
    refine X_xor_topfree T ha.1 hb.1 hab (F := fun z => xor (Wa z) (xor (xor ka kb) (Wb z)))
      ?_ (outW_xor T ha hb)
    intro s hs z c
    have e1 := lit_topfree T hp b s hs z c
    have e2 := lit_topfree T hp' b' s hs z c
    rw [hpa, hpb]; simp only [e1, e2]
  -- equal member `W`s are impossible
  have noEq : ∀ {ia ib : ℕ} {Wa Wb : BF m} {ka kb : Bool} {j : ℕ}, OutW T u ia Wa ka →
      OutW T u ib Wb kb → T.g ia ≠ T.g ib → Wa = T.g j → Wb = T.g j → False := by
    intro ia ib Wa Wb ka kb j ha hb hab hWa hWb
    apply X_xor_topfree T ha.1 hb.1 hab (F := fun _ => xor ka kb) (fun _ _ _ _ => rfl)
    intro y
    rw [outW_xor T ha hb y, hWa, hWb]
    cases T.g j y <;> cases ka <;> cases kb <;> rfl
  have nnPair : ∀ {ia ib : ℕ} {Wa Wb : BF m} {ka kb : Bool} {ja jb : ℕ}, OutW T u ia Wa ka →
      OutW T u ib Wb kb → ja < jb → Wa = T.g ja → Wb = T.g jb →
      ∀ c, NonNew T.g (Zc T.Tt c) jb := by
    intro ia ib Wa Wb ka kb ja jb ha hb hlt hWa hWb c
    refine nn_of_rel T.Tt T.toCx hlt (xor ka kb) (fun z => ?_)
    have := outW_rel T ha hb c z
    rw [hWa, hWb] at this
    exact this
  have nnLit : ∀ {ia ib : ℕ} {Wa Wb : BF m} {ka kb : Bool} {jb : ℕ}, OutW T u ia Wa ka →
      OutW T u ib Wb kb → (∃ p, p ∉ T.Tt ∧ ∃ b, Wa = lit p b) → Wb = T.g jb →
      ∀ c, NonNew T.g (Zc T.Tt c) jb := by
    intro ia ib Wa Wb ka kb jb ha hb ⟨p, hp, b, hpa⟩ hWb c
    left
    refine Or.inr ⟨p, xor (xor ka kb) b, funext fun z => ?_⟩
    have := outW_rel T ha hb c z
    rw [hpa, hWb] at this
    simp only [precomp]
    rw [this]
    simp [lit, Zc, hp]
  rcases h1.2.2 with hl1 | ⟨j1, hj1, hW1⟩ <;> rcases h2.2.2 with hl2 | ⟨j2, hj2, hW2⟩ <;>
    rcases h3.2.2 with hl3 | ⟨j3, hj3, hW3⟩
  · exact (noLit2 h1 h2 d12 hl1 hl2).elim
  · exact (noLit2 h1 h2 d12 hl1 hl2).elim
  · exact (noLit2 h1 h3 d13 hl1 hl3).elim
  · have : j2 ≠ j3 := fun e => noEq h2 h3 d23 hW2 (e ▸ hW3)
    exact pair_good T hH ho hu goodu h2 h3 d23 hj2 hj3 hW2 hW3 (nnLit h1 h2 hl1 hW2)
      (nnLit h1 h3 hl1 hW3)
  · exact (noLit2 h2 h3 d23 hl2 hl3).elim
  · exact pair_good T hH ho hu goodu h1 h3 d13 hj1 hj3 hW1 hW3 (nnLit h2 h1 hl2 hW1)
      (nnLit h2 h3 hl2 hW3)
  · exact pair_good T hH ho hu goodu h1 h2 d12 hj1 hj2 hW1 hW2 (nnLit h3 h1 hl3 hW1)
      (nnLit h3 h2 hl3 hW2)
  · have n12 : j1 ≠ j2 := fun e => noEq h1 h2 d12 hW1 (e ▸ hW2)
    have n13 : j1 ≠ j3 := fun e => noEq h1 h3 d13 hW1 (e ▸ hW3)
    have n23 : j2 ≠ j3 := fun e => noEq h2 h3 d23 hW2 (e ▸ hW3)
    by_cases m1 : j1 < j2 ∧ j1 < j3
    · exact pair_good T hH ho hu goodu h2 h3 d23 hj2 hj3 hW2 hW3
        (nnPair h1 h2 m1.1 hW1 hW2) (nnPair h1 h3 m1.2 hW1 hW3)
    · by_cases m2 : j2 < j1 ∧ j2 < j3
      · exact pair_good T hH ho hu goodu h1 h3 d13 hj1 hj3 hW1 hW3
          (nnPair h2 h1 m2.1 hW2 hW1) (nnPair h2 h3 m2.2 hW2 hW3)
      · have m3 : j3 < j1 ∧ j3 < j2 := by omega
        exact pair_good T hH ho hu goodu h1 h2 d12 hj1 hj2 hW1 hW2
          (nnPair h3 h1 m3.1 hW3 hW1) (nnPair h3 h2 m3.2 hW3 hW2)

/-- Another top output either gives a second usable index or has the same merged input `u`. -/
theorem other_out (hH : HSmall T) (hno : ∀ s ∈ T.Tt, ¬AO T s) {o u : ℕ} (ho : FirstX T o)
    (hnc : ∀ c, ¬ConstOn T.Tt c (T.g u)) (goodu : ∀ c, Good T c u) {i : ℕ} (hi : i < T.n)
    (hiX : IsXf T.Tt (T.g i)) : TwoExtra T ∨ ∃ W k, OutW T u i W k := by
  have hnl := hnl_of T hH hi (fun s hs => B5X T hs hiX) (fun s hs h => absurd h (hno s hs))
  have neU : ∀ {c e}, ConstOn T.Tt c (T.g e) → e ≠ u := fun hc e => hnc _ (e ▸ hc)
  rcases lemmaO T hi (fun c z => ZcX T.hT hiX c z) hnl with
      ⟨c, ja, jb, hja, hjb, hne, hU, hV, hca, hcb⟩ | ⟨ui, hui, Wi, ki, hgate, hW, hnn, hcst⟩
  · left
    by_cases hXX : IsXf T.Tt (T.g ja) ∧ IsXf T.Tt (T.g jb)
    · exfalso
      refine X_not_fun2 T.hT hiX hXX.1 hXX.2 (fun e => ?_) (fun e => ?_) (T.op i) ?_
      · exact absurd (T.inj i hi ja (lt_trans hja hi) e) (by omega)
      · exact absurd (T.inj i hi jb (lt_trans hjb hi) e) (by omega)
      · intro z; rw [T.gate i hi, hU, hV]
    · have hp : ∃ p, p < i ∧ ¬IsXf T.Tt (T.g p) ∧ ConstOn T.Tt c (T.g p) := by
        by_cases ha : IsXf T.Tt (T.g ja)
        · exact ⟨jb, hjb, fun h => hXX ⟨ha, h⟩, hcb⟩
        · exact ⟨ja, hja, ha, hca⟩
      obtain ⟨p, hpi, hpX, hpc⟩ := hp
      obtain ⟨e, he, hec⟩ := good_below' T hH (lt_trans hpi hi) hpX hpc
      exact ⟨c, u, e, (neU hec).symm, goodu c, he⟩
  · by_cases hX : IsXf T.Tt (T.g ui)
    · left
      obtain ⟨jw, hjw, hWj, hcj⟩ := hcst false ⟨false, fun z => ZcX T.hT hX false z⟩
      have hjwX : ¬IsXf T.Tt (T.g jw) := by
        intro hjX
        rcases X_xor3 T.hT hiX hX hjX ki (fun z => by rw [hgate, hWj]) with e | e | e
        · exact absurd (T.inj i hi ui (lt_trans hui hi) e) (by omega)
        · exact absurd (T.inj i hi jw (lt_trans (lt_trans hjw hui) hi) e) (by omega)
        · exact absurd (T.inj ui (lt_trans hui hi) jw (lt_trans (lt_trans hjw hui) hi) e)
            (by omega)
      obtain ⟨e, he, hec⟩ := good_below' T hH (lt_trans (lt_trans hjw hui) hi) hjwX hcj
      exact ⟨false, u, e, (neU hec).symm, goodu false, he⟩
    · have hR := notR_of_out T hH hiX hgate hW
      by_cases hue : ui = u
      · subst hue
        exact Or.inr ⟨Wi, ki, hiX, hgate, hW⟩
      · left
        exact ⟨false, u, ui, Ne.symm hue, goodu false,
          ⟨lt_trans hui hi, hnn false, hX, hR⟩⟩

/-- **Two usable extra indices** in THETA0 when the first top output is XOR-type. -/
theorem two_extra_xor (hH : HSmall T) (hno : ∀ s ∈ T.Tt, ¬AO T s) {o : ℕ} (ho : FirstX T o)
    (hx : ∃ k, ∀ a b, T.op o a b = xor (xor a b) k) : TwoExtra T := by
  have hnl := hnl_of T hH ho.1 (fun s hs => B5X T hs ho.2.1) (fun s hs h => absurd h (hno s hs))
  obtain ⟨u, hu, W', k', hgate, hW', hnn, hcst⟩ :=
    lemmaOx T ho.1 (fun c z => ZcX T.hT ho.2.1 c z) hx hnl
  have huR := notR_of_out T hH ho.2.1 hgate hW'
  have goodu : ∀ c, Good T c u := fun c => ⟨lt_trans hu ho.1, hnn c, ho.2.2 u hu, huR⟩
  by_cases hc : ∃ c, ConstOn T.Tt c (T.g u)
  · obtain ⟨c, hcu⟩ := hc
    obtain ⟨jw, hjw, -, hcj⟩ := hcst c hcu
    obtain ⟨e, he, hge, -⟩ := good_below T hH ho (lt_trans hjw hu) hcj
    exact ⟨c, u, e, by omega, goodu c, hge⟩
  · push Not at hc
    have h0 : OutW T u o W' k' := ⟨ho.2.1, hgate, hW'⟩
    have oth := fun {i} (hi : i < T.n) (hiX : IsXf T.Tt (T.g i)) =>
      other_out T hH hno ho hc goodu hi hiX
    have hA : IsXf T.Tt (T.g T.iA) := Or.inl T.hiA.2
    have hM : IsXf T.Tt (T.g T.iM) := Or.inr (Or.inl T.hiM.2)
    have hO : IsXf T.Tt (T.g T.iO) := Or.inr (Or.inr T.hiO.2)
    have nAM : T.g T.iA ≠ T.g T.iM := by rw [T.hiA.2, T.hiM.2]; exact thr_ne32 T.hT
    have nAO : T.g T.iA ≠ T.g T.iO := by rw [T.hiA.2, T.hiO.2]; exact thr_ne31 T.hT
    have nMO : T.g T.iM ≠ T.g T.iO := by rw [T.hiM.2, T.hiO.2]; exact thr_ne21 T.hT
    have go := ho.2.1
    rcases go with e | e | e
    · rcases oth T.hiM.1 hM with h | ⟨W2, k2, h2⟩
      · exact h
      rcases oth T.hiO.1 hO with h | ⟨W3, k3, h3⟩
      · exact h
      exact final_W T hH ho hu goodu h0 h2 h3 (by rw [e, ← T.hiA.2]; exact nAM)
        (by rw [e, ← T.hiA.2]; exact nAO) nMO
    · rcases oth T.hiA.1 hA with h | ⟨W2, k2, h2⟩
      · exact h
      rcases oth T.hiO.1 hO with h | ⟨W3, k3, h3⟩
      · exact h
      exact final_W T hH ho hu goodu h0 h2 h3 (by rw [e, ← T.hiM.2]; exact Ne.symm nAM)
        (by rw [e, ← T.hiM.2]; exact nMO) nAO
    · rcases oth T.hiA.1 hA with h | ⟨W2, k2, h2⟩
      · exact h
      rcases oth T.hiM.1 hM with h | ⟨W3, k3, h3⟩
      · exact h
      exact final_W T hH ho hu goodu h0 h2 h3 (by rw [e, ← T.hiO.2]; exact Ne.symm nAO)
        (by rw [e, ← T.hiO.2]; exact Ne.symm nMO) nAM

/-- Two usable extra indices give eight non-new indices (THETA0). -/
theorem eight_of_two_extra (hH : HSmall T) (hno : ∀ s ∈ T.Tt, ¬AO T s) (h2 : TwoExtra T) :
    ∃ c, ∃ I : Finset ℕ, I.card = 8 ∧ ∀ i ∈ I, i < T.n ∧ NonNew T.g (Zc T.Tt c) i := by
  obtain ⟨c, x, y, hxy, ⟨hx, hnx, hxX, hxR⟩, ⟨hy, hny, hyX, hyR⟩⟩ := h2
  have hsing : ∀ s ∈ T.Tt, ∃ r, Sing T s r := fun s hs =>
    (classify T hH hs).resolve_right (hno s hs)
  obtain ⟨s0, hs0⟩ : T.Tt.Nonempty := Finset.card_pos.1 (by rw [T.hT]; omega)
  obtain ⟨s1, s2, h01, h02, h12, hTt⟩ := triple T.hT hs0
  have hs1 : s1 ∈ T.Tt := by rw [hTt]; simp
  have hs2 : s2 ∈ T.Tt := by rw [hTt]; simp
  obtain ⟨r0, hr0⟩ := hsing s0 hs0
  obtain ⟨r1, hr1⟩ := hsing s1 hs1
  obtain ⟨r2, hr2⟩ := hsing s2 hs2
  have d01 : r0 ≠ r1 := fun h => sing_ne T hH hs0 hs1 h01 hr0 (h ▸ hr1)
  have d02 : r0 ≠ r2 := fun h => sing_ne T hH hs0 hs2 h02 hr0 (h ▸ hr2)
  have d12 : r1 ≠ r2 := fun h => sing_ne T hH hs1 hs2 h12 hr1 (h ▸ hr2)
  have xA := T.iA_ne_iM
  have xB := T.iA_ne_iO
  have xC := T.iM_ne_iO
  have ne_of : ∀ {s r}, s ∈ T.Tt → Sing T s r → r ≠ T.iA ∧ r ≠ T.iM ∧ r ≠ T.iO := by
    intro s r hs hr
    have h := rX T hH hs hr
    refine ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_⟩
    · rw [e]; exact Or.inl T.hiA.2
    · rw [e]; exact Or.inr (Or.inl T.hiM.2)
    · rw [e]; exact Or.inr (Or.inr T.hiO.2)
  obtain ⟨a0, a1, a2⟩ := ne_of hs0 hr0
  obtain ⟨b0, b1, b2⟩ := ne_of hs1 hr1
  obtain ⟨e0, e1, e2⟩ := ne_of hs2 hr2
  have notX : ∀ {j}, ¬IsXf T.Tt (T.g j) → j ≠ T.iA ∧ j ≠ T.iM ∧ j ≠ T.iO := fun hX =>
    ⟨fun e => hX (by rw [e]; exact Or.inl T.hiA.2),
      fun e => hX (by rw [e]; exact Or.inr (Or.inl T.hiM.2)),
      fun e => hX (by rw [e]; exact Or.inr (Or.inr T.hiO.2))⟩
  have notR : ∀ {j}, ¬IsR T j → j ≠ r0 ∧ j ≠ r1 ∧ j ≠ r2 := fun hR =>
    ⟨fun e => hR ⟨s0, hs0, e ▸ hr0⟩, fun e => hR ⟨s1, hs1, e ▸ hr1⟩,
      fun e => hR ⟨s2, hs2, e ▸ hr2⟩⟩
  obtain ⟨xa, xb, xc⟩ := notX hxX
  obtain ⟨ya, yb, yc⟩ := notX hyX
  obtain ⟨x0, x1, x2⟩ := notR hxR
  obtain ⟨y0, y1, y2⟩ := notR hyR
  refine ⟨c, {T.iA, T.iM, T.iO, r0, r1, r2, x, y}, card_eight ?_, ?_⟩
  · simp [List.nodup_cons, xA, xB, xC, a0.symm, b0.symm, e0.symm, xa.symm, a1.symm, b1.symm,
      e1.symm, xb.symm, a2.symm, b2.symm, e2.symm, xc.symm, d01, d02, d12, x0.symm, x1.symm,
      x2.symm, ya.symm, yb.symm, yc.symm, y0.symm, y1.symm, y2.symm, hxy]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨T.hiA.1, nn_X T c T.hiA.1 (Or.inl T.hiA.2)⟩
    · exact ⟨T.hiM.1, nn_X T c T.hiM.1 (Or.inr (Or.inl T.hiM.2))⟩
    · exact ⟨T.hiO.1, nn_X T c T.hiO.1 (Or.inr (Or.inr T.hiO.2))⟩
    · exact ⟨hr0.1.1, nn_sing T c hs0 hr0⟩
    · exact ⟨hr1.1.1, nn_sing T c hs1 hr1⟩
    · exact ⟨hr2.1.1, nn_sing T c hs2 hr2⟩
    · exact ⟨hx, hnx⟩
    · exact ⟨hy, hny⟩


/-- **Eight non-new indices** in THETA0 when the first top output is XOR-type. -/
theorem theta0_xor_eight (hH : HSmall T) (hno : ∀ s ∈ T.Tt, ¬AO T s) {o : ℕ} (ho : FirstX T o)
    (hx : ∃ k, ∀ a b, T.op o a b = xor (xor a b) k) :
    ∃ c, ∃ I : Finset ℕ, I.card = 8 ∧ ∀ i ∈ I, i < T.n ∧ NonNew T.g (Zc T.Tt c) i :=
  eight_of_two_extra T hH hno (two_extra_xor T hH hno ho hx)

/-- **Eight non-new indices in THETA0**, every type of first top output. -/
theorem theta0_eight (hH : HSmall T) (hno : ∀ s ∈ T.Tt, ¬AO T s) {o : ℕ} (ho : FirstX T o) :
    ∃ c, ∃ I : Finset ℕ, I.card = 8 ∧ ∀ i ∈ I, i < T.n ∧ NonNew T.g (Zc T.Tt c) i := by
  have hnl := hnl_of T hH ho.1 (fun s hs => B5X T hs ho.2.1) (fun s hs h => absurd h (hno s hs))
  have hg := T.gate o ho.1
  rcases op_classify (T.op o) with ⟨φ, hφ⟩ | ⟨φ, hφ⟩ | ⟨k, hk⟩ | hand
  · exact (deg_bad T.toCx ho.1 (T.wU o ho.1) φ (by rw [hg]; funext z; exact hφ _ _)).elim
  · exact (deg_bad T.toCx ho.1 (T.wV o ho.1) φ (by rw [hg]; funext z; exact hφ _ _)).elim
  · exact theta0_xor_eight T hH hno ho ⟨k, hk⟩
  · exact theta0_and_eight T hH hno ho hand

end

end Theta
end SortVsCheck
