module

public import SortVsCheck.Cell33ThetaE

/-!
# Cell `(3,3)` THETA, part F: Lemma O (analysis of a gate that is constant on both subcubes)
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ} (T : Tc m)

theorem deg_bad (C : Cx m) {i : ℕ} (hi : i < C.n) {W : BF m}
    (hW : Triv W ∨ ∃ j < i, W = C.g j) (φ : Bool → Bool)
    (hφ : C.g i = fun z => φ (W z)) : False := by
  have hnt := C.nt i hi
  rcases hW with hT | ⟨j, hj, rfl⟩
  · exact hnt (by rw [hφ]; exact triv_comp φ hT)
  · have hjn : j < C.n := lt_trans hj hi
    have z0i := C.z0 i hi
    have z0j := C.z0 j hjn
    rw [hφ] at z0i
    simp only [z0j] at z0i
    cases h1 : φ true
    · apply hnt
      rw [hφ]
      exact Or.inl ⟨false, funext fun z => by cases hz : C.g j z <;> simp_all⟩
    · have : C.g i = C.g j := by
        rw [hφ]; funext z; cases hz : C.g j z <;> simp_all
      exact absurd (C.inj i hi j hjn this) (by omega)

theorem nn_of_rel {c : Bool} (Tt : Finset (Fin m)) (C : Cx m) {w u : ℕ} (hw : w < u) (κ : Bool)
    (hrel : ∀ z, C.g u (Zc Tt c z) = xor κ (C.g w (Zc Tt c z))) : NonNew C.g (Zc Tt c) u := by
  have eq : precomp (Zc Tt c) (C.g u) = fun y => xor κ (precomp (Zc Tt c) (C.g w) y) := by
    funext y; exact hrel y
  rcases comp_bool (xor κ) (precomp (Zc Tt c) (C.g w)) with h | h
  · left; rw [eq]; exact Or.inl h
  · by_cases hT : Triv (precomp (Zc Tt c) (C.g w))
    · left; rw [eq]; exact (triv_congr h).2 hT
    · right; exact ⟨w, hw, hT, by rw [eq]; exact h.symm⟩

theorem wclass {i : ℕ} (hnl : ∀ p ∈ T.Tt, ∀ b, T.U i ≠ lit p b ∧ T.V i ≠ lit p b)
    {W : BF m} (hW0 : W = T.U i ∨ W = T.V i) (hW : Triv W ∨ ∃ j < i, W = T.g j) :
    (∃ k : Bool, W = fun _ => k) ∨ (∃ p, p ∉ T.Tt ∧ ∃ b, W = lit p b) ∨
      ∃ j < i, W = T.g j := by
  rcases hW with (⟨k, hk⟩ | ⟨p, b, hp⟩) | h
  · exact Or.inl ⟨k, hk⟩
  · by_cases hpT : p ∈ T.Tt
    · exfalso
      rcases hW0 with rfl | rfl
      · exact (hnl p hpT b).1 hp
      · exact (hnl p hpT b).2 hp
    · exact Or.inr (Or.inl ⟨p, hpT, b, hp⟩)
  · exact Or.inr (Or.inr h)

/-- Conclusion of Lemma O, AND type: both inputs are members constant on `Q_c`. -/
def LemOA (i : ℕ) : Prop :=
  ∃ c ju jv, ju < i ∧ jv < i ∧ ju ≠ jv ∧ T.U i = T.g ju ∧ T.V i = T.g jv ∧
    ConstOn T.Tt c (T.g ju) ∧ ConstOn T.Tt c (T.g jv)

/-- Conclusion of Lemma O, XOR type. -/
def LemOB (i : ℕ) : Prop :=
  ∃ u, u < i ∧ ∃ (W' : BF m) (k' : Bool),
    (∀ z, T.g i z = xor (T.g u z) (xor k' (W' z))) ∧
    ((∃ p, p ∉ T.Tt ∧ ∃ b, W' = lit p b) ∨ ∃ jw < u, W' = T.g jw) ∧
    (∀ c, NonNew T.g (Zc T.Tt c) u) ∧
    (∀ c, ConstOn T.Tt c (T.g u) → ∃ jw < u, W' = T.g jw ∧ ConstOn T.Tt c (T.g jw))

theorem lemmaO {i : ℕ} (hi : i < T.n) (hc : ∀ c z, T.g i (Zc T.Tt c z) = c)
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
  · -- AND type
    left
    have gx : ∀ z, T.g i z = xor k (decide (T.U i z = x0 ∧ T.V i z = y0)) := by
      intro z; rw [hg]; exact hk _ _
    have hconst : ∀ z, T.U i (Zc T.Tt (xor k true) z) = x0 ∧ T.V i (Zc T.Tt (xor k true) z) = y0 := by
      intro z
      have := hc (xor k true) z
      rw [gx] at this
      have hd : decide (T.U i (Zc T.Tt (xor k true) z) = x0 ∧
          T.V i (Zc T.Tt (xor k true) z) = y0) = true := by
        revert this
        generalize decide (T.U i (Zc T.Tt (xor k true) z) = x0 ∧
          T.V i (Zc T.Tt (xor k true) z) = y0) = d
        cases d <;> cases k <;> simp
      exact of_decide_eq_true hd
    have hdU : ∃ ju < i, T.U i = T.g ju := by
      rcases cU with ⟨k0, hk0⟩ | ⟨p, hp, b, hb⟩ | h
      · exfalso
        refine deg_bad T.toCx hi hwV (fun v => xor k (decide (k0 = x0 ∧ v = y0))) ?_
        rw [hg]; funext z; rw [hk]; simp [hk0]
      · exfalso
        apply not_constOn_lit hp b (c := xor k true)
        refine ⟨x0, fun z => ?_⟩
        rw [← hb]; exact (hconst z).1
      · exact h
    have hdV : ∃ jv < i, T.V i = T.g jv := by
      rcases cV with ⟨k0, hk0⟩ | ⟨p, hp, b, hb⟩ | h
      · exfalso
        refine deg_bad T.toCx hi hwU (fun u => xor k (decide (u = x0 ∧ k0 = y0))) ?_
        rw [hg]; funext z; rw [hk]; simp [hk0]
      · exfalso
        apply not_constOn_lit hp b (c := xor k true)
        refine ⟨y0, fun z => ?_⟩
        rw [← hb]; exact (hconst z).2
      · exact h
    obtain ⟨ju, hju, hUj⟩ := hdU
    obtain ⟨jv, hjv, hVj⟩ := hdV
    have hne : ju ≠ jv := by
      rintro rfl
      refine deg_bad T.toCx hi hwU (fun u => xor k (decide (u = x0 ∧ u = y0))) ?_
      rw [hg]; funext z; simp only [hk, hUj, hVj]
    refine ⟨xor k true, ju, jv, hju, hjv, hne, hUj, hVj, ⟨x0, fun z => ?_⟩, ⟨y0, fun z => ?_⟩⟩
    · rw [← hUj]; exact (hconst z).1
    · rw [← hVj]; exact (hconst z).2

end

end Theta
end SortVsCheck
