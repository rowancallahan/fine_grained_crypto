module

public import SortVsCheck.Cell33ThetaK

/-!
# Cell `(3, w)` THETA, part L: an eighth non-new index in THETA0 (AND/OR-type first output)

Towards `L8Theta` (`Cell33Eight.lean`). In THETA0 (every top has a singleton XOR first reader) with
the first top output `o*` of AND/OR type, some constant `c` makes eight indices non-new under
`Z(0,c)`: the three outputs, the three readers, and two more (`data/cell33/EIGHT.md`, sections 6
and 8). This file: the auxiliary lemmas.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ} (T : Tc m)

/-- Three distinct members of a three-element set are the set. -/
theorem tt_eq {Tt : Finset (Fin m)} (hT : Tt.card = 3) {s t w : Fin m} (hs : s ∈ Tt) (ht : t ∈ Tt)
    (hw : w ∈ Tt) (hst : s ≠ t) (hsw : s ≠ w) (htw : t ≠ w) : Tt = {s, t, w} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hT, Finset.card_insert_of_notMem (by simp [hst, hsw]),
      Finset.card_insert_of_notMem (by simp [htw]), Finset.card_singleton]

theorem isXf_thr {Tt : Finset (Fin m)} {f : BF m} (hf : IsXf Tt f) :
    ∃ k, (k = 3 ∨ k = 2 ∨ k = 1) ∧ f = thrOn Tt k := by
  rcases hf with h | h | h
  · exact ⟨3, Or.inl rfl, h⟩
  · exact ⟨2, Or.inr (Or.inl rfl), h⟩
  · exact ⟨1, Or.inr (Or.inr rfl), h⟩

/-- Flipping two tops together changes every top output somewhere. -/
theorem joint_flip {Tt : Finset (Fin m)} (hT : Tt.card = 3) {s t : Fin m} (hs : s ∈ Tt)
    (ht : t ∈ Tt) (hst : s ≠ t) {f : BF m} (hf : IsXf Tt f) :
    ∃ z, f (upd s false (upd t false z)) ≠ f (upd s true (upd t true z)) := by
  obtain ⟨w, hw, hws, hwt⟩ : ∃ w ∈ Tt, w ≠ s ∧ w ≠ t := by
    by_contra h
    push Not at h
    have hsub : Tt ⊆ {s, t} := by
      intro x hx
      by_cases h1 : x = s
      · simp [h1]
      · simp [h x hx h1]
    have := Finset.card_le_card hsub
    have h2 := Finset.card_le_two (a := s) (b := t)
    omega
  rw [tt_eq hT hs ht hw hst (Ne.symm hws) (Ne.symm hwt)] at hf
  obtain ⟨k, hk, rfl⟩ := isXf_thr hf
  refine ⟨fun _ => decide (k = 3), ?_⟩
  rw [thrOn_three hst (Ne.symm hws) (Ne.symm hwt), thrOn_three hst (Ne.symm hws) (Ne.symm hwt)]
  simp only [upd_same, upd_ne hst.symm, upd_ne hws, upd_ne hwt]
  rcases hk with rfl | rfl | rfl <;> simp

/-- A top output with one top fixed is constant in a second top for a suitable value of the
third. -/
theorem block_third {Tt : Finset (Fin m)} (hT : Tt.card = 3) {s t w : Fin m} (hs : s ∈ Tt)
    (ht : t ∈ Tt) (hw : w ∈ Tt) (hst : s ≠ t) (hsw : s ≠ w) (htw : t ≠ w) {f : BF m}
    (hf : IsXf Tt f) (α : Bool) : ∃ β, ∀ z,
      f (upd s α (upd w β (upd t false z))) = f (upd s α (upd w β (upd t true z))) := by
  rw [tt_eq hT hs ht hw hst hsw htw] at hf
  obtain ⟨k, hk, rfl⟩ := isXf_thr hf
  refine ⟨decide (k = 1) || (decide (k = 2) && α), fun z => ?_⟩
  rw [thrOn_three hst hsw htw, thrOn_three hst hsw htw]
  simp only [upd_same, upd_ne hst.symm, upd_ne hsw.symm, upd_ne htw.symm, upd_ne hsw,
    upd_ne htw]
  rcases hk with rfl | rfl | rfl <;> cases α <;> simp

/-- The mask of a singleton reader that is constant on `Q_c` is a member, constant on `Q_c`. -/
theorem mask_of (hH : HSmall T) (c : Bool) {s : Fin m} (hs : s ∈ T.Tt) {r : ℕ} (hsing : Sing T s r)
    (hrc : ConstOn T.Tt c (T.g r)) :
    ∃ j < r, ∃ b, (∀ z, T.g r z = xor (z s) (xor b (T.g j z))) ∧ ConstOn T.Tt c (T.g j) ∧
      IndepOf s (T.g j) := by
  obtain ⟨k, hk⟩ := hrc
  obtain ⟨W, b, hWmem, hWI, hgW⟩ := xor_reader T hH hs hsing
  have hr : r < T.n := hsing.1.1
  have hWc : ConstOn T.Tt c W := by
    refine ⟨xor b (xor c k), fun z => ?_⟩
    have := hgW (Zc T.Tt c z)
    rw [hk z] at this
    have e : Zc T.Tt c z s = c := by simp [Zc, hs]
    rw [e] at this
    have alg : ∀ (b c k w : Bool), k = xor c (xor b w) → w = xor b (xor c k) := by decide
    exact alg _ _ _ _ this
  have hwire : Triv W ∨ ∃ j < r, W = T.g j := by
    rcases hWmem with rfl | rfl
    · exact T.wU r hr
    · exact T.wV r hr
  rcases hwire with ((⟨k0, hk0⟩ | ⟨p, b', hp⟩) | ⟨j, hj, hWj⟩)
  · exfalso
    apply T.nt r hr
    have : T.g r = lit s (xor b k0) := by
      funext z; rw [hgW z, hk0]; simp only [lit]; cases b <;> cases k0 <;> cases z s <;> rfl
    rw [this]; exact triv_lit s _
  · exfalso
    by_cases hps : p = s
    · subst hps
      rw [hp] at hWI
      have := hWI (fun _ => false) true
      have := hWI (fun _ => false) false
      simp_all [lit]
    · by_cases hpT : p ∈ T.Tt
      · have hrp : Rd T.toCx p r := by
          refine ⟨hr, b', ?_⟩
          rcases hWmem with rfl | rfl
          · exact Or.inl hp
          · exact Or.inr hp
        exact s3 T hH hs hpT (Ne.symm hps) (rd_of_firstDep T.toCx hsing.1) hrp
      · rw [hp] at hWc
        exact not_constOn_lit hpT b' hWc
  · subst hWj
    exact ⟨j, hj, b, hgW, hWc, hWI⟩

/-- Indices before the first reader of `s` are independent of `s`. -/
theorem indep_before {s : Fin m} {r : ℕ} (hsing : Sing T s r) {j : ℕ} (hj : j < r) :
    IndepOf s (T.g j) := hsing.1.2.2 j hj

/-- A member independent of all three tops and constant on `Q_c` is trivial. -/
theorem triv_of_topfree {f : BF m} (hI : ∀ s ∈ T.Tt, IndepOf s f) {c : Bool}
    (hc : ConstOn T.Tt c f) : Triv f := by
  obtain ⟨k, hk⟩ := hc
  refine Or.inl ⟨k, funext fun z => ?_⟩
  rw [← hk z]
  obtain ⟨s0, hs0⟩ : T.Tt.Nonempty := Finset.card_pos.1 (by rw [T.hT]; omega)
  obtain ⟨s1, s2, h01, h02, h12, hTt⟩ := triple T.hT hs0
  have hs1 : s1 ∈ T.Tt := by rw [hTt]; simp
  have hs2 : s2 ∈ T.Tt := by rw [hTt]; simp
  have e : Zc T.Tt c z = upd s0 c (upd s1 c (upd s2 c z)) := by
    funext p
    simp only [Zc, upd, Function.update]
    by_cases h0 : p = s0
    · subst h0; simp [hs0]
    · by_cases h1 : p = s1
      · subst h1; simp [hs1, h0]
      · by_cases h2 : p = s2
        · subst h2; simp [hs2, h0, h1]
        · have : p ∉ T.Tt := by rw [hTt]; simp [h0, h1, h2]
          simp [this, h0, h1, h2]
  rw [e, hI s0 hs0, hI s1 hs1, hI s2 hs2]

/-- **Lemma O** for a member with value `xor κ c` on `Q_c`. -/
theorem lemmaOk {i : ℕ} (hi : i < T.n) (κ : Bool) (hc : ∀ c z, T.g i (Zc T.Tt c z) = xor κ c)
    (hnl : ∀ p ∈ T.Tt, ∀ b, T.U i ≠ lit p b ∧ T.V i ≠ lit p b) :
    LemOA T i ∨ LemOB T i := by
  have hg := T.gate i hi
  have hwU := T.wU i hi
  have hwV := T.wV i hi
  have cU := wclass T hnl (Or.inl rfl) hwU
  have cV := wclass T hnl (Or.inr rfl) hwV
  rcases op_classify (T.op i) with ⟨φ, hφ⟩ | ⟨φ, hφ⟩ | ⟨k, hk⟩ | ⟨x0, y0, k, hk⟩
  · exfalso
    exact deg_bad T.toCx hi hwU φ (by rw [hg]; funext z; exact hφ _ _)
  · exfalso
    exact deg_bad T.toCx hi hwV φ (by rw [hg]; funext z; exact hφ _ _)
  · -- XOR type
    right
    have gx : ∀ z, T.g i z = xor (xor (T.U i z) (T.V i z)) k := by
      intro z; rw [hg]; exact hk _ _
    have rel : ∀ c z, T.U i (Zc T.Tt c z) = xor (xor k (xor κ c)) (T.V i (Zc T.Tt c z)) := by
      intro c z
      have := hc c z
      rw [gx] at this
      revert this
      generalize T.U i (Zc T.Tt c z) = a
      generalize T.V i (Zc T.Tt c z) = b
      cases a <;> cases b <;> cases k <;> cases c <;> cases κ <;> simp
    have rel' : ∀ c z, T.V i (Zc T.Tt c z) = xor (xor k (xor κ c)) (T.U i (Zc T.Tt c z)) := by
      intro c z
      have := rel c z
      revert this
      generalize T.U i (Zc T.Tt c z) = a
      generalize T.V i (Zc T.Tt c z) = b
      cases a <;> cases b <;> cases k <;> cases c <;> cases κ <;> simp
    -- a low literal `W` and a member `g j`
    have mkB_lit : ∀ (W : BF m) (p : Fin m), p ∉ T.Tt → ∀ (b : Bool) (j : ℕ), j < i →
        W = lit p b → (∀ z, T.g i z = xor (T.g j z) (xor k (W z))) →
        (∀ c z, T.g j (Zc T.Tt c z) = xor (xor k (xor κ c)) (W (Zc T.Tt c z))) → LemOB T i := by
      intro W p hp b j hj hW hgW hrel
      subst hW
      refine ⟨j, hj, lit p b, k, hgW, Or.inl ⟨p, hp, b, rfl⟩, ?_, ?_⟩
      · intro c
        left
        right
        refine ⟨p, xor (xor k (xor κ c)) b, ?_⟩
        funext z
        simp [precomp, hrel, lit, Zc, hp]
      · intro c ⟨κ0, hκ⟩
        exfalso
        apply not_constOn_lit hp b (c := c)
        refine ⟨xor (xor k (xor κ c)) κ0, fun z => ?_⟩
        have := hrel c z
        rw [hκ] at this
        revert this
        generalize lit p b (Zc T.Tt c z) = a
        cases a <;> cases κ0 <;> cases κ <;> cases k <;> cases c <;> simp
    -- two members, `jv < ju`
    have mkB_mem : ∀ ju jv : ℕ, ju < i → jv < ju →
        (∀ z, T.g i z = xor (T.g ju z) (xor k (T.g jv z))) →
        (∀ c z, T.g ju (Zc T.Tt c z) = xor (xor k (xor κ c)) (T.g jv (Zc T.Tt c z))) → LemOB T i := by
      intro ju jv hju hjv hgW hrel
      refine ⟨ju, hju, T.g jv, k, hgW, Or.inr ⟨jv, hjv, rfl⟩, ?_, ?_⟩
      · intro c
        exact nn_of_rel T.Tt T.toCx hjv (xor k (xor κ c)) (hrel c)
      · intro c ⟨κ0, hκ⟩
        refine ⟨jv, hjv, rfl, xor (xor k (xor κ c)) κ0, fun z => ?_⟩
        have := hrel c z
        rw [hκ] at this
        revert this
        generalize T.g jv (Zc T.Tt c z) = a
        cases a <;> cases κ0 <;> cases κ <;> cases k <;> cases c <;> simp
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
  · -- AND type
    left
    have gx : ∀ z, T.g i z = xor k (decide (T.U i z = x0 ∧ T.V i z = y0)) := by
      intro z; rw [hg]; exact hk _ _
    have hconst : ∀ z, T.U i (Zc T.Tt (xor κ (xor k true)) z) = x0 ∧ T.V i (Zc T.Tt (xor κ (xor k true)) z) = y0 := by
      intro z
      have := hc (xor κ (xor k true)) z
      rw [gx] at this
      have hd : decide (T.U i (Zc T.Tt (xor κ (xor k true)) z) = x0 ∧
          T.V i (Zc T.Tt (xor κ (xor k true)) z) = y0) = true := by
        revert this
        generalize decide (T.U i (Zc T.Tt (xor κ (xor k true)) z) = x0 ∧
          T.V i (Zc T.Tt (xor κ (xor k true)) z) = y0) = d
        cases d <;> cases k <;> cases κ <;> simp
      exact of_decide_eq_true hd
    have hdU : ∃ ju < i, T.U i = T.g ju := by
      rcases cU with ⟨k0, hk0⟩ | ⟨p, hp, b, hb⟩ | h
      · exfalso
        refine deg_bad T.toCx hi hwV (fun v => xor k (decide (k0 = x0 ∧ v = y0))) ?_
        rw [hg]; funext z; rw [hk]; simp [hk0]
      · exfalso
        apply not_constOn_lit hp b (c := xor κ (xor k true))
        refine ⟨x0, fun z => ?_⟩
        rw [← hb]; exact (hconst z).1
      · exact h
    have hdV : ∃ jv < i, T.V i = T.g jv := by
      rcases cV with ⟨k0, hk0⟩ | ⟨p, hp, b, hb⟩ | h
      · exfalso
        refine deg_bad T.toCx hi hwU (fun u => xor k (decide (u = x0 ∧ k0 = y0))) ?_
        rw [hg]; funext z; rw [hk]; simp [hk0]
      · exfalso
        apply not_constOn_lit hp b (c := xor κ (xor k true))
        refine ⟨y0, fun z => ?_⟩
        rw [← hb]; exact (hconst z).2
      · exact h
    obtain ⟨ju, hju, hUj⟩ := hdU
    obtain ⟨jv, hjv, hVj⟩ := hdV
    have hne : ju ≠ jv := by
      rintro rfl
      refine deg_bad T.toCx hi hwU (fun u => xor k (decide (u = x0 ∧ u = y0))) ?_
      rw [hg]; funext z; simp only [hk, hUj, hVj]
    refine ⟨xor κ (xor k true), ju, jv, hju, hjv, hne, hUj, hVj, ⟨x0, fun z => ?_⟩, ⟨y0, fun z => ?_⟩⟩
    · rw [← hUj]; exact (hconst z).1
    · rw [← hVj]; exact (hconst z).2

end

end Theta
end SortVsCheck
