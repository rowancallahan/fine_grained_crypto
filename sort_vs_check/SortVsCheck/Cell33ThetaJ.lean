module

public import SortVsCheck.Cell33ThetaI

/-!
# Cell `(3,3)` THETA, part J: the case THETA1 (one top is read by the AND and the OR)
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ} (T : Tc m)

theorem notIndep_xor_of_indep {s : Fin m} {G : BF m} (hG : IndepOf s G) :
    ¬IndepOf s (fun z => xor (z s) (G z)) := by
  intro hI
  have h1 := hI (fun _ => false) true
  have h2 := hI (fun _ => false) false
  simp only [upd_same] at h1 h2
  rw [hG _ true] at h1
  rw [hG _ false] at h2
  rw [← h2] at h1
  revert h1
  cases G (fun _ => false) <;> simp

theorem theta1 (hH : HSmall T) {t0 : Fin m} (ht0 : t0 ∈ T.Tt) (hao : AO T t0) :
    ∃ c, ∃ I : Finset ℕ, I.card = 7 ∧ ∀ i ∈ I, i < T.n ∧ NonNew T.g (Zc T.Tt c) i := by
  obtain ⟨s1, s2, h01, h02, h12, hTt⟩ := triple T.hT ht0
  have hs1 : s1 ∈ T.Tt := by rw [hTt]; simp
  have hs2 : s2 ∈ T.Tt := by rw [hTt]; simp
  have hsing : ∀ s ∈ T.Tt, s ≠ t0 → ∃ r, Sing T s r := fun s hs hne =>
    (classify T hH hs).resolve_right (fun h => s4 T ht0 hs hne.symm hao h |>.elim)
  obtain ⟨r1, hr1⟩ := hsing s1 hs1 h01.symm
  obtain ⟨r2, hr2⟩ := hsing s2 hs2 h02.symm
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
  obtain ⟨a1, a2, a3⟩ := ne_of hs1 hr1
  obtain ⟨b1, b2, b3⟩ := ne_of hs2 hr2
  -- the first reader of `t0`
  obtain ⟨f1, hf1⟩ := T.firstDep_exists ht0
  have hf1X : f1 = T.iA ∨ f1 = T.iO := (hao f1).1 (rd_of_firstDep T.toCx hf1)
  have hfA : f1 ≤ T.iA := fd_le T hf1 (dep_of_flip (flipX T.hT ht0 (Or.inl T.hiA.2)))
  have hfO : f1 ≤ T.iO := fd_le T hf1 (dep_of_flip (flipX T.hT ht0 (Or.inr (Or.inr T.hiO.2))))
  have hf1n : f1 < T.n := hf1.1
  obtain ⟨q, Φ, hq, hΦ, hgq⟩ := exists_q T hH hTt h01 h02 h12 hf1 hf1X
  have hqn : q < T.n := lt_trans hq hf1n
  have hΦc : ∀ c, Φ c c = c := by
    intro c; rcases hΦ with rfl | rfl <;> cases c <;> rfl
  -- properties of q
  have q1 : IndepOf t0 (T.g q) := by
    intro z c
    rw [hgq, hgq]
    simp only [upd_ne h01.symm, upd_ne h02.symm]
  have qX : ¬IsXf T.Tt (T.g q) := notX_of_indep T ht0 q1
  have q2 : ∀ c z, T.g q (Zc T.Tt c z) = c := by
    intro c z
    rw [hgq]
    simp [Zc, hs1, hs2, hΦc]
  have q3 : ∀ s ∈ T.Tt, ¬IndepOf s (fun z => xor (z s) (T.g q z)) := by
    intro s hs
    rw [hTt] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact notIndep_xor_of_indep q1
    · intro hI
      have h1 := hI (fun _ => false) true
      have h2 := hI (fun _ => false) false
      have h3 := hI (fun _ => true) true
      have h4 := hI (fun _ => true) false
      rcases hΦ with rfl | rfl <;>
        simp [hgq, upd_same, upd_ne h12.symm] at h1 h2 h3 h4 <;> simp_all
    · intro hI
      have h1 := hI (fun _ => false) true
      have h2 := hI (fun _ => false) false
      have h3 := hI (fun _ => true) true
      have h4 := hI (fun _ => true) false
      rcases hΦ with rfl | rfl <;>
        simp [hgq, upd_same, upd_ne h12] at h1 h2 h3 h4 <;> simp_all
  have qr1 : q ≠ r1 := by
    intro e
    subst e
    obtain ⟨W, b, -, hWI, hg⟩ := xor_reader T hH hs1 hr1
    exact q3 s1 hs1 (indep_of_xor_form hWI hg)
  have qr2 : q ≠ r2 := by
    intro e
    subst e
    obtain ⟨W, b, -, hWI, hg⟩ := xor_reader T hH hs2 hr2
    exact q3 s2 hs2 (indep_of_xor_form hWI hg)
  have qA : q ≠ T.iA := fun e => qX (by rw [e]; exact Or.inl T.hiA.2)
  have qM : q ≠ T.iM := fun e => qX (by rw [e]; exact Or.inr (Or.inl T.hiM.2))
  have qO : q ≠ T.iO := fun e => qX (by rw [e]; exact Or.inr (Or.inr T.hiO.2))
  -- the seventh element
  have key : ∃ c x, x < q ∧ NonNew T.g (Zc T.Tt c) x ∧ ¬IsXf T.Tt (T.g x) ∧ ¬IsR T x := by
    have hnl := hnl_of T hH hqn q3 (fun s hs h => ⟨qA, qO⟩)
    -- elements below `f1` are not `A` or `O`
    have below : ∀ j, j < q → j ≠ T.iA ∧ j ≠ T.iO := fun j hj =>
      ⟨by omega, by omega⟩
    have notXof : ∀ j, j < q → j ≠ T.iM → ¬IsXf T.Tt (T.g j) := by
      intro j hj hjM hX
      have jn : j < T.n := lt_trans hj hqn
      rcases isX_idx T jn hX with e | e | e
      · exact (below j hj).1 e
      · exact hjM e
      · exact (below j hj).2 e
    have finish : ∀ c p, p < q → p ≠ T.iM → ConstOn T.Tt c (T.g p) →
        ∃ c x, x < q ∧ NonNew T.g (Zc T.Tt c) x ∧ ¬IsXf T.Tt (T.g x) ∧ ¬IsR T x := by
      intro c p hp hpM hcp
      by_cases hR : IsR T p
      · obtain ⟨j, hj, hcj, hRj, hXj⟩ := lemmaU T hH c p hR hcp
        exact ⟨c, j, lt_trans hj hp, nn_const T hcj, hXj, hRj⟩
      · exact ⟨c, p, hp, nn_const T hcp, notXof p hp hpM, hR⟩
    rcases lemmaO T hqn q2 hnl with ⟨c, ju, jv, hju, hjv, hne, hUj, hVj, hcu, hcv⟩ |
        ⟨u, hu, W', k', hgate, hW', hnn, hconst⟩
    · by_cases hjuM : ju = T.iM
      · exact finish c jv hjv (fun e => hne (hjuM.trans e.symm)) hcv
      · exact finish c ju hju hjuM hcu
    · by_cases huX : IsXf T.Tt (T.g u)
      · have hun : u < T.n := lt_trans hu hqn
        have huM : u = T.iM := by
          rcases isX_idx T hun huX with e | e | e
          · exact absurd e (below u hu).1
          · exact e
          · exact absurd e (below u hu).2
        obtain ⟨jw, hjw, -, hcw⟩ := hconst false ⟨false, fun z => ZcX T.hT huX false z⟩
        exact finish false jw (lt_trans hjw hu) (by omega) hcw
      · refine ⟨false, u, hu, hnn false, huX, ?_⟩
        rintro ⟨s, hs, hus⟩
        obtain ⟨Wu, bu, -, hWuI, hgu⟩ := xor_reader T hH hs hus
        have hW'I : IndepOf s W' := by
          rcases hW' with ⟨p, hp, b, rfl⟩ | ⟨jw, hjw, rfl⟩
          · exact indep_lit (fun h => hp (by rw [h]; exact hs)) b
          · exact hus.1.2.2 jw hjw
        exact q3 s hs (indep_xor2 hWuI hW'I hgu hgate)
  obtain ⟨c, x, hxq, hnn, hxX, hxR⟩ := key
  have xa : x ≠ T.iA := fun e => hxX (by rw [e]; exact Or.inl T.hiA.2)
  have xb : x ≠ T.iM := fun e => hxX (by rw [e]; exact Or.inr (Or.inl T.hiM.2))
  have xc : x ≠ T.iO := fun e => hxX (by rw [e]; exact Or.inr (Or.inr T.hiO.2))
  have x1 : x ≠ r1 := fun e => hxR ⟨s1, hs1, e ▸ hr1⟩
  have x2 : x ≠ r2 := fun e => hxR ⟨s2, hs2, e ▸ hr2⟩
  have xq : x ≠ q := by omega
  refine ⟨c, {T.iA, T.iM, T.iO, r1, r2, q, x}, card_seven ?_, ?_⟩
  · simp [List.nodup_cons, xA, xB, xC, a1.symm, b1.symm, xa.symm, a2.symm, b2.symm, xb.symm,
      a3.symm, b3.symm, xc.symm, d12, x1.symm, x2.symm, qA.symm, qM.symm, qO.symm, qr1.symm,
      qr2.symm, xq.symm]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨T.hiA.1, nn_X T c T.hiA.1 (Or.inl T.hiA.2)⟩
    · exact ⟨T.hiM.1, nn_X T c T.hiM.1 (Or.inr (Or.inl T.hiM.2))⟩
    · exact ⟨T.hiO.1, nn_X T c T.hiO.1 (Or.inr (Or.inr T.hiO.2))⟩
    · exact ⟨hr1.1.1, nn_sing T c hs1 hr1⟩
    · exact ⟨hr2.1.1, nn_sing T c hs2 hr2⟩
    · exact ⟨hqn, nn_const T ⟨c, q2 c⟩⟩
    · exact ⟨lt_trans hxq hqn, hnn⟩

end

end Theta
end SortVsCheck
