module

public import SortVsCheck.Cell33ThetaF

/-!
# Cell `(3,3)` THETA, part G: Lemma U and the case THETA0
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ} (T : Tc m)

/-- `r` is the singleton first reader of some top. -/
def IsR (r : ℕ) : Prop := ∃ s ∈ T.Tt, Sing T s r

theorem xor_bool (c a b : Bool) : xor c (xor (xor c a) b) = xor a b := by
  cases c <;> cases a <;> cases b <;> rfl

theorem indep_of_xor_form {s : Fin m} {W : BF m} {G : BF m} {b : Bool} (hWI : IndepOf s W)
    (hG : ∀ z, G z = xor (z s) (xor b (W z))) : IndepOf s (fun z => xor (z s) (G z)) := by
  intro z c
  simp only [hG, upd_same, hWI z c]
  cases c <;> cases z s <;> cases b <;> cases W z <;> rfl

theorem B5X {s : Fin m} (hs : s ∈ T.Tt) {f : BF m} (hf : IsXf T.Tt f) :
    ¬IndepOf s (fun z => xor (z s) (f z)) := by
  intro hI
  obtain ⟨z, hz⟩ := noflipX T.hT hs hf
  have h1 := hI z false
  have h2 := hI z true
  simp only [upd_same] at h1 h2
  rw [← h1] at h2
  rw [hz] at h2
  revert h2
  cases f (upd s true z) <;> simp

theorem hnl_of (hH : HSmall T) {i : ℕ} (hi : i < T.n)
    (hB5 : ∀ s ∈ T.Tt, ¬IndepOf s (fun z => xor (z s) (T.g i z)))
    (hAO : ∀ s ∈ T.Tt, AO T s → i ≠ T.iA ∧ i ≠ T.iO) :
    ∀ p ∈ T.Tt, ∀ b, T.U i ≠ lit p b ∧ T.V i ≠ lit p b := by
  have key : ∀ p ∈ T.Tt, Rd T.toCx p i → False := by
    intro p hp hrd
    rcases classify T hH hp with ⟨r, hr⟩ | hao
    · have hir : i = r := hr.2 i hrd
      subst hir
      obtain ⟨W, b, -, hWI, hg⟩ := xor_reader T hH hp hr
      exact hB5 p hp (indep_of_xor_form hWI hg)
    · rcases (hao i).1 hrd with h | h
      · exact (hAO p hp hao).1 h
      · exact (hAO p hp hao).2 h
  intro p hp b
  exact ⟨fun h => key p hp ⟨hi, b, Or.inl h⟩, fun h => key p hp ⟨hi, b, Or.inr h⟩⟩

theorem nn_X (c : Bool) {j : ℕ} (hj : j < T.n) (hX : IsXf T.Tt (T.g j)) :
    NonNew T.g (Zc T.Tt c) j :=
  Or.inl (triv_of_constOn ⟨c, fun z => ZcX T.hT hX c z⟩)

theorem nn_const {c : Bool} {j : ℕ} (h : ConstOn T.Tt c (T.g j)) : NonNew T.g (Zc T.Tt c) j :=
  Or.inl (triv_of_constOn h)

theorem nn_sing (c : Bool) {s : Fin m} (hs : s ∈ T.Tt) {r : ℕ} (hr : Sing T s r) :
    NonNew T.g (Zc T.Tt c) r :=
  nn_of_rd T.toCx (Zc_atom T.Tt c) (s := s) (c := c) (fun z => by simp [Zc, hs])
    (rd_of_firstDep T.toCx hr.1)

theorem notX_of_indep {s : Fin m} (hs : s ∈ T.Tt) {j : ℕ} (hI : IndepOf s (T.g j)) :
    ¬IsXf T.Tt (T.g j) := by
  intro hX
  exact dep_of_flip (flipX T.hT hs hX) hI

/-- **Lemma U** (unmasking). -/
theorem lemmaU (hH : HSmall T) (c : Bool) :
    ∀ r, IsR T r → ConstOn T.Tt c (T.g r) →
      ∃ j, j < r ∧ ConstOn T.Tt c (T.g j) ∧ ¬IsR T j ∧ ¬IsXf T.Tt (T.g j) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rintro ⟨s, hs, hsing⟩ ⟨k, hk⟩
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
    · have hjn : j < T.n := lt_trans hj hr
      have hI : IndepOf s (T.g j) := by rw [← hWj]; exact hWI
      have hconst : ConstOn T.Tt c (T.g j) := by rw [← hWj]; exact hWc
      by_cases hR : IsR T j
      · obtain ⟨j', hj', h1, h2, h3⟩ := ih j hj hR hconst
        exact ⟨j', lt_trans hj' hj, h1, h2, h3⟩
      · exact ⟨j, hj, hconst, hR, notX_of_indep T hs hI⟩

end

end Theta
end SortVsCheck
