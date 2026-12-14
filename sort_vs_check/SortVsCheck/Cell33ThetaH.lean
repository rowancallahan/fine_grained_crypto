module

public import SortVsCheck.Cell33ThetaG

/-!
# Cell `(3,3)` THETA, part H: the case THETA0 (no top is read by both the AND and the OR)
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ} (T : Tc m)

theorem indep_xor2 {s : Fin m} {Wu W' G gu : BF m} {bu k' : Bool} (hWuI : IndepOf s Wu)
    (hW'I : IndepOf s W') (hgu : ∀ z, gu z = xor (z s) (xor bu (Wu z)))
    (hG : ∀ z, G z = xor (gu z) (xor k' (W' z))) : IndepOf s (fun z => xor (z s) (G z)) := by
  intro z c
  simp only [hG, hgu, upd_same, hWuI z c, hW'I z c]
  cases c <;> cases z s <;> cases bu <;> cases k' <;> cases Wu z <;> cases W' z <;> rfl

theorem rX (hH : HSmall T) {s : Fin m} {r : ℕ} (hs : s ∈ T.Tt) (hr : Sing T s r) :
    ¬IsXf T.Tt (T.g r) := by
  obtain ⟨W, b, -, hWI, hg⟩ := xor_reader T hH hs hr
  exact xor_not_X T hs hWI hg

/-- Collect seven distinct indices. -/
theorem card_seven {a b c d e f g : ℕ} (h : [a, b, c, d, e, f, g].Nodup) :
    ({a, b, c, d, e, f, g} : Finset ℕ).card = 7 := by
  have := List.toFinset_card_of_nodup h
  simpa using this

theorem theta0 (hH : HSmall T) (hno : ∀ s ∈ T.Tt, ¬AO T s) :
    ∃ c, ∃ I : Finset ℕ, I.card = 7 ∧ ∀ i ∈ I, i < T.n ∧ NonNew T.g (Zc T.Tt c) i := by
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
  -- the seventh element
  have key : ∃ c x, x < T.n ∧ NonNew T.g (Zc T.Tt c) x ∧ ¬IsXf T.Tt (T.g x) ∧ ¬IsR T x := by
    obtain ⟨o, ⟨ho, hoX⟩, homin⟩ : ∃ o, (o < T.n ∧ IsXf T.Tt (T.g o)) ∧
        ∀ j < o, ¬(j < T.n ∧ IsXf T.Tt (T.g j)) := by
      have hP : ∃ i, i < T.n ∧ IsXf T.Tt (T.g i) := ⟨T.iA, T.hiA.1, Or.inl T.hiA.2⟩
      exact ⟨Nat.find hP, Nat.find_spec hP, fun j hj => Nat.find_min hP hj⟩
    have hnotX : ∀ j < o, ¬IsXf T.Tt (T.g j) := fun j hj hX => homin j hj ⟨lt_trans hj ho, hX⟩
    have hc : ∀ c z, T.g o (Zc T.Tt c z) = c := fun c z => ZcX T.hT hoX c z
    have hnl := hnl_of T hH ho (fun s hs => B5X T hs hoX) (fun s hs h => absurd h (hno s hs))
    rcases lemmaO T ho hc hnl with ⟨c, ju, jv, hju, hjv, hne, hUj, hVj, hcu, hcv⟩ |
        ⟨u, hu, W', k', hgate, hW', hnn, hconst⟩
    · by_cases hR : IsR T ju
      · obtain ⟨j, hj, hcj, hRj, hXj⟩ := lemmaU T hH c ju hR hcu
        exact ⟨c, j, lt_trans (lt_trans hj hju) ho, nn_const T hcj, hXj, hRj⟩
      · exact ⟨c, ju, lt_trans hju ho, nn_const T hcu, hnotX ju hju, hR⟩
    · refine ⟨false, u, lt_trans hu ho, hnn false, hnotX u hu, ?_⟩
      rintro ⟨s, hs, hus⟩
      obtain ⟨Wu, bu, -, hWuI, hgu⟩ := xor_reader T hH hs hus
      have hW'I : IndepOf s W' := by
        rcases hW' with ⟨p, hp, b, rfl⟩ | ⟨jw, hjw, rfl⟩
        · exact indep_lit (fun h => hp (by rw [h]; exact hs)) b
        · exact hus.1.2.2 jw hjw
      exact B5X T hs hoX (indep_xor2 hWuI hW'I hgu hgate)
  obtain ⟨c, x, hx, hnn, hxX, hxR⟩ := key
  have xa : x ≠ T.iA := fun e => hxX (by rw [e]; exact Or.inl T.hiA.2)
  have xb : x ≠ T.iM := fun e => hxX (by rw [e]; exact Or.inr (Or.inl T.hiM.2))
  have xc : x ≠ T.iO := fun e => hxX (by rw [e]; exact Or.inr (Or.inr T.hiO.2))
  have x0 : x ≠ r0 := fun e => hxR ⟨s0, hs0, e ▸ hr0⟩
  have x1 : x ≠ r1 := fun e => hxR ⟨s1, hs1, e ▸ hr1⟩
  have x2 : x ≠ r2 := fun e => hxR ⟨s2, hs2, e ▸ hr2⟩
  refine ⟨c, {T.iA, T.iM, T.iO, r0, r1, r2, x}, card_seven ?_, ?_⟩
  · simp [List.nodup_cons, xA, xB, xC, a0.symm, b0.symm, e0.symm, xa.symm, a1.symm, b1.symm,
      e1.symm, xb.symm, a2.symm, b2.symm, e2.symm, xc.symm, d01, d02, d12, x0.symm, x1.symm,
      x2.symm]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨T.hiA.1, nn_X T c T.hiA.1 (Or.inl T.hiA.2)⟩
    · exact ⟨T.hiM.1, nn_X T c T.hiM.1 (Or.inr (Or.inl T.hiM.2))⟩
    · exact ⟨T.hiO.1, nn_X T c T.hiO.1 (Or.inr (Or.inr T.hiO.2))⟩
    · exact ⟨hr0.1.1, nn_sing T c hs0 hr0⟩
    · exact ⟨hr1.1.1, nn_sing T c hs1 hr1⟩
    · exact ⟨hr2.1.1, nn_sing T c hs2 hr2⟩
    · exact ⟨hx, hnn⟩

end

end Theta
end SortVsCheck
