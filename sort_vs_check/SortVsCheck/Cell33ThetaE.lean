module

public import SortVsCheck.Cell33ThetaD

/-!
# Cell `(3,3)` THETA, part E: a singleton reader is XOR-type (S2)
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ} (T : Tc m)

theorem flipX_all {s : Fin m} (hs : s ∈ T.Tt) (z : Fin m → Bool) :
    ∃ f, IsXf T.Tt f ∧ f (upd s false z) ≠ f (upd s true z) := by
  obtain ⟨s', s'', h1, h2, h3, hTt⟩ := triple T.hT hs
  rw [hTt]
  cases hx : z s' <;> cases hy : z s''
  · exact ⟨thrOn {s, s', s''} 1, Or.inr (Or.inr rfl), by
      simp [thrOn_three h1 h2 h3, upd_same, upd_ne h1.symm, upd_ne h2.symm, hx, hy]⟩
  · exact ⟨thrOn {s, s', s''} 2, Or.inr (Or.inl rfl), by
      simp [thrOn_three h1 h2 h3, upd_same, upd_ne h1.symm, upd_ne h2.symm, hx, hy]⟩
  · exact ⟨thrOn {s, s', s''} 2, Or.inr (Or.inl rfl), by
      simp [thrOn_three h1 h2 h3, upd_same, upd_ne h1.symm, upd_ne h2.symm, hx, hy]⟩
  · exact ⟨thrOn {s, s', s''} 3, Or.inl rfl, by
      simp [thrOn_three h1 h2 h3, upd_same, upd_ne h1.symm, upd_ne h2.symm, hx, hy]⟩

theorem exists_index_of_X {f : BF m} (hf : IsXf T.Tt f) : ∃ k, k < T.n ∧ T.g k = f := by
  rcases hf with rfl | rfl | rfl
  · exact ⟨T.iA, T.hiA⟩
  · exact ⟨T.iM, T.hiM⟩
  · exact ⟨T.iO, T.hiO⟩

/-- `f` has equal cofactors in `s` wherever `g0` does. -/
def FacG (g0 : BF m) (s : Fin m) (f : BF m) : Prop :=
  ∀ z, g0 (upd s false z) = g0 (upd s true z) → f (upd s false z) = f (upd s true z)

theorem facG_op (g0 : BF m) (s : Fin m) (op : Bool → Bool → Bool) (u v : BF m)
    (hu : FacG g0 s u) (hv : FacG g0 s v) : FacG g0 s (fun z => op (u z) (v z)) := by
  intro z hz
  change op (u _) (v _) = op (u _) (v _)
  rw [hu z hz, hv z hz]

theorem triv_nonFacG {g0 : BF m} {s : Fin m} {W : BF m} (hT : Triv W) (hF : ¬FacG g0 s W) :
    ∃ b, W = lit s b := by
  rcases hT with ⟨k, rfl⟩ | ⟨p, b, rfl⟩
  · exact absurd (fun _ _ => rfl) hF
  · by_cases hp : p = s
    · subst hp; exact ⟨b, rfl⟩
    · exact absurd (fun z _ => by simp [upd_ne hp]) hF

theorem xor_reader (hH : HSmall T) {s : Fin m} (hs : s ∈ T.Tt) {r : ℕ} (hr : Sing T s r) :
    ∃ (W : BF m) (b : Bool), (W = T.U r ∨ W = T.V r) ∧ IndepOf s W ∧
      ∀ z, T.g r z = xor (z s) (xor b (W z)) := by
  obtain ⟨hrf, hsing⟩ := hr
  obtain ⟨b0, hcase⟩ := first_form T.toCx hrf
  obtain ⟨h, W, hWmem, hWI, hg⟩ : ∃ (h : Bool → Bool → Bool) (W : BF m),
      (W = T.U r ∨ W = T.V r) ∧ IndepOf s W ∧ T.g r = fun z => h (z s) (W z) := by
    rcases hcase with ⟨hU, hV⟩ | ⟨hV, hU⟩
    · refine ⟨fun x y => T.op r (xor b0 x) y, T.V r, Or.inr rfl, hV, ?_⟩
      rw [T.gate r hrf.1, hU]; rfl
    · refine ⟨fun x y => T.op r y (xor b0 x), T.U r, Or.inl rfl, hU, ?_⟩
      rw [T.gate r hrf.1, hV]; rfl
  have hnt := T.nt r hrf.1
  rcases op_trichotomy h with ⟨b', hb'⟩ | ⟨β, hβ⟩ | ⟨k, hk⟩
  · exact ⟨W, b', hWmem, hWI, fun z => by rw [hg]; exact hb' _ _⟩
  · exfalso
    have hWβ : ∃ z0, W z0 = β := by
      by_contra hno
      push Not at hno
      apply hnt
      have : T.g r = fun y => (fun x : Bool => h x (!β)) (y s) := by
        rw [hg]; funext y
        have := hno y
        cases hw : W y <;> cases hb : β <;> simp_all
      rw [this]
      exact triv_comp (fun x : Bool => h x (!β)) (triv_proj s)
    obtain ⟨z0, hz0⟩ := hWβ
    obtain ⟨f, hfX, hfl⟩ := flipX_all T hs z0
    obtain ⟨k0, hk0, hk0f⟩ := exists_index_of_X T hfX
    have hex : ∃ k, k < T.n ∧ ¬FacG (T.g r) s (T.g k) := by
      refine ⟨k0, hk0, fun hF => hfl ?_⟩
      rw [← hk0f]
      apply hF z0
      have e1 := hWI z0 false
      have e2 := hWI z0 true
      rw [hg]
      simp only [e1, e2, hz0, upd_same]
      exact hβ
    obtain ⟨k, hk, hkF, W', hW', hWT, hWF⟩ :=
      first_nonfac T.toCx (FacG (T.g r) s) (fun op u v hu hv => facG_op _ s op u v hu hv) hex
    obtain ⟨b, hb⟩ := triv_nonFacG hWT hWF
    have hrk : Rd T.toCx s k := ⟨hk, b, by rcases hW' with rfl | rfl; exacts [Or.inl hb, Or.inr hb]⟩
    have := hsing k hrk
    subst this
    exact hkF (fun z hz => hz)
  · exfalso
    apply hnt
    have : T.g r = lit s k := by
      rw [hg]; funext z; simp [lit, hk, Bool.xor_comm]
    rw [this]; exact triv_lit s k

theorem xor_not_X {s : Fin m} (hs : s ∈ T.Tt) {r : ℕ} {W : BF m} {b : Bool} (hWI : IndepOf s W)
    (hg : ∀ z, T.g r z = xor (z s) (xor b (W z))) : ¬IsXf T.Tt (T.g r) := by
  intro hX
  obtain ⟨z, hz⟩ := noflipX T.hT hs hX
  have e1 := hWI z false
  have e2 := hWI z true
  rw [hg, hg] at hz
  simp only [upd_same, e1, e2] at hz
  cases hb : W z <;> cases b <;> simp_all

theorem sing_ne {s s' : Fin m} (hH : HSmall T) (hs : s ∈ T.Tt) (hs' : s' ∈ T.Tt) (hne : s ≠ s')
    {r : ℕ} (h : Sing T s r) (h' : Sing T s' r) : False :=
  s3 T hH hs hs' hne (rd_of_firstDep T.toCx h.1) (rd_of_firstDep T.toCx h'.1)

end

end Theta
end SortVsCheck
