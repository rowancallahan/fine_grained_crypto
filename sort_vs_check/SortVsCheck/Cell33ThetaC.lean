module

public import SortVsCheck.Cell33ThetaB

/-!
# Cell `(3,3)` THETA, part C: facts about the three top outputs
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ}

theorem thrOn_three {x y w : Fin m} (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w) (k : ℕ)
    (z : Fin m → Bool) :
    thrOn ({x, y, w} : Finset (Fin m)) k z =
      decide (k ≤ (z x).toNat + (z y).toNat + (z w).toNat) := by
  have : (({x, y, w} : Finset (Fin m)).filter (fun t => z t = true)).card =
      (z x).toNat + (z y).toNat + (z w).toNat := by
    rw [Finset.card_filter, Finset.sum_insert (by simp [hxy, hxw]),
      Finset.sum_insert (by simpa using hyw), Finset.sum_singleton]
    cases hx : z x <;> cases hy : z y <;> cases hw : z w <;> simp
  simp only [thrOn, this]

theorem triple {Tt : Finset (Fin m)} (hT : Tt.card = 3) {s : Fin m} (hs : s ∈ Tt) :
    ∃ s' s'', s ≠ s' ∧ s ≠ s'' ∧ s' ≠ s'' ∧ Tt = {s, s', s''} := by
  obtain ⟨x, y, w, hxy, hxw, hyw, rfl⟩ := Finset.card_eq_three.1 hT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨y, w, hxy, hxw, hyw, rfl⟩
  · exact ⟨x, w, hxy.symm, hyw, hxw, by ext; simp; tauto⟩
  · exact ⟨x, y, hxw.symm, hyw.symm, hxy, by ext; simp; tauto⟩

/-- The three top outputs. -/
def IsXf (Tt : Finset (Fin m)) (f : BF m) : Prop :=
  f = thrOn Tt 3 ∨ f = thrOn Tt 2 ∨ f = thrOn Tt 1

theorem flipX {Tt : Finset (Fin m)} (hT : Tt.card = 3) {s : Fin m} (hs : s ∈ Tt) {f : BF m}
    (hf : IsXf Tt f) : ∃ z, f (upd s false z) ≠ f (upd s true z) := by
  obtain ⟨s', s'', h1, h2, h3, rfl⟩ := triple hT hs
  rcases hf with rfl | rfl | rfl
  · refine ⟨fun _ => true, ?_⟩
    simp [thrOn_three h1 h2 h3, upd_same, upd_ne h1.symm, upd_ne h2.symm]
  · refine ⟨fun p => decide (p = s'), ?_⟩
    simp [thrOn_three h1 h2 h3, upd_same, upd_ne h1.symm, upd_ne h2.symm, Ne.symm h3]
  · refine ⟨fun _ => false, ?_⟩
    simp [thrOn_three h1 h2 h3, upd_same, upd_ne h1.symm, upd_ne h2.symm]

theorem noflipX {Tt : Finset (Fin m)} (hT : Tt.card = 3) {s : Fin m} (hs : s ∈ Tt) {f : BF m}
    (hf : IsXf Tt f) : ∃ z, f (upd s false z) = f (upd s true z) := by
  obtain ⟨s', s'', h1, h2, h3, rfl⟩ := triple hT hs
  rcases hf with rfl | rfl | rfl
  · refine ⟨fun _ => false, ?_⟩
    simp [thrOn_three h1 h2 h3, upd_same, upd_ne h1.symm, upd_ne h2.symm]
  · refine ⟨fun _ => false, ?_⟩
    simp [thrOn_three h1 h2 h3, upd_same, upd_ne h1.symm, upd_ne h2.symm]
  · refine ⟨fun _ => true, ?_⟩
    simp [thrOn_three h1 h2 h3, upd_same, upd_ne h1.symm, upd_ne h2.symm]

theorem ZcX {Tt : Finset (Fin m)} (hT : Tt.card = 3) {f : BF m} (hf : IsXf Tt f) (c : Bool)
    (z : Fin m → Bool) : f (Zc Tt c z) = c := by
  obtain ⟨x, y, w, hxy, hxw, hyw, rfl⟩ := Finset.card_eq_three.1 hT
  have e1 : Zc ({x, y, w} : Finset (Fin m)) c z x = c := by simp [Zc]
  have e2 : Zc ({x, y, w} : Finset (Fin m)) c z y = c := by simp [Zc]
  have e3 : Zc ({x, y, w} : Finset (Fin m)) c z w = c := by simp [Zc]
  rcases hf with rfl | rfl | rfl <;>
    (rw [thrOn_three hxy hxw hyw, e1, e2, e3]; cases c <;> simp)

/-- `A3` is constant `false` once a top is fixed to `0`. -/
theorem A_upd {Tt : Finset (Fin m)} (hT : Tt.card = 3) {s : Fin m} (hs : s ∈ Tt) (z : Fin m → Bool) :
    thrOn Tt 3 (upd s false z) = false := by
  obtain ⟨s', s'', h1, h2, h3, rfl⟩ := triple hT hs
  rw [thrOn_three h1 h2 h3, upd_same, upd_ne h1.symm, upd_ne h2.symm]
  have a := Bool.toNat_le (z s')
  have b := Bool.toNat_le (z s'')
  simp; omega

theorem O_upd {Tt : Finset (Fin m)} (hT : Tt.card = 3) {s : Fin m} (hs : s ∈ Tt) (z : Fin m → Bool) :
    thrOn Tt 1 (upd s true z) = true := by
  obtain ⟨s', s'', h1, h2, h3, rfl⟩ := triple hT hs
  rw [thrOn_three h1 h2 h3, upd_same]
  simp only [Bool.toNat_true, decide_eq_true_eq]
  omega

theorem thr_ne32 {Tt : Finset (Fin m)} (hT : Tt.card = 3) : thrOn Tt 3 ≠ thrOn Tt 2 := by
  obtain ⟨x, y, w, hxy, hxw, hyw, rfl⟩ := Finset.card_eq_three.1 hT
  intro h
  have := congrFun h (fun p => decide (p = x ∨ p = y))
  simp [thrOn_three hxy hxw hyw, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm] at this

theorem thr_ne31 {Tt : Finset (Fin m)} (hT : Tt.card = 3) : thrOn Tt 3 ≠ thrOn Tt 1 := by
  obtain ⟨x, y, w, hxy, hxw, hyw, rfl⟩ := Finset.card_eq_three.1 hT
  intro h
  have := congrFun h (fun p => decide (p = x))
  simp [thrOn_three hxy hxw hyw, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm] at this

theorem thr_ne21 {Tt : Finset (Fin m)} (hT : Tt.card = 3) : thrOn Tt 2 ≠ thrOn Tt 1 := by
  obtain ⟨x, y, w, hxy, hxw, hyw, rfl⟩ := Finset.card_eq_three.1 hT
  intro h
  have := congrFun h (fun p => decide (p = x))
  simp [thrOn_three hxy hxw hyw, hxy, hxw, hyw, hxy.symm, hxw.symm, hyw.symm] at this

/-- No `G (x, y)` makes both the OR and the majority of the tops factor through it. -/
theorem exists_nonfac3 {Tt : Finset (Fin m)} (hT : Tt.card = 3) {x y : Fin m} (hx : x ∈ Tt)
    (hy : y ∈ Tt) (hxy : x ≠ y) (G : Bool → Bool → Bool) :
    ¬Fac x y G (thrOn Tt 1) ∨ ¬Fac x y G (thrOn Tt 2) := by
  obtain ⟨y', w, h1, h2, h3, hTt⟩ := triple hT hx
  have hyy : y = y' ∨ y = w := by
    rw [hTt] at hy; simp at hy; rcases hy with h | h | h
    · exact absurd h.symm hxy
    · exact Or.inl h
    · exact Or.inr h
  -- the third top
  obtain ⟨v, hvx, hvy, hTt'⟩ : ∃ v, v ≠ x ∧ v ≠ y ∧ Tt = {x, y, v} := by
    rcases hyy with rfl | rfl
    · exact ⟨w, h2.symm, h3.symm, hTt⟩
    · exact ⟨y', h1.symm, h3, by rw [hTt]; ext; simp; tauto⟩
  subst hTt'
  have hyx := hxy.symm
  by_cases e1 : G false false = G true false
  · left; intro hF
    have := hF (fun _ => false) (fun k => decide (k = x)) (by intro i hx' hy'; simp [hx'])
      (by simpa [hyx] using e1)
    simp [thrOn_three hxy hvx.symm hvy.symm, hvx, hvy, hxy] at this
  by_cases e2 : G false false = G false true
  · left; intro hF
    have := hF (fun _ => false) (fun k => decide (k = y)) (by intro i hx' hy'; simp [hy'])
      (by simpa [hxy] using e2)
    simp [thrOn_three hxy hvx.symm hvy.symm, hvx, hvy, hxy, hyx] at this
  by_cases e3 : G false false = G true true
  · left; intro hF
    have := hF (fun _ => false) (fun k => decide (k = x) || decide (k = y))
      (by intro i hx' hy'; simp [hx', hy']) (by simpa using e3)
    simp [thrOn_three hxy hvx.symm hvy.symm, hvx, hvy, hxy, hyx] at this
  · right; intro hF
    have h4 : G true false = G true true := by
      cases hA : G false false <;> cases hB : G true false <;> cases hC : G true true <;>
        simp_all
    have := hF (fun k => decide (k = x)) (fun k => decide (k = x) || decide (k = y))
      (by intro i hx' hy'; simp [hx', hy']) (by simpa [hyx] using h4)
    simp [thrOn_three hxy hvx.symm hvy.symm, hvx, hvy, hxy, hyx] at this

end

end Theta
end SortVsCheck
