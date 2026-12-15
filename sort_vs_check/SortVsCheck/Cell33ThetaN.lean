module

public import SortVsCheck.Cell33ThetaM

/-!
# Cell `(3, w)` THETA, part N: facts about the three top outputs used for XOR-type `o*`

* `thr_pt`: on the points `pt j` (the first `j` of three tops set) a threshold is `[k ≤ j]`;
* `X_not_fun2`: no top output is a two-input function of the other two;
* `X_xor3`: `X_a ⊕ X_b ⊕ X_c` is not constant for three top outputs unless two coincide;
* `X_mixed`: `X_a ⊕ X_b ⊕ s ⊕ t` is not `A ⊕ B` with `A` independent of `s`, `B` of `t`;
* `X_xor_toplit`: `X_a ⊕ X_b` (distinct) is not a function of the lows only.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ}

/-- The point with the first `j` of the tops `s, t, w` set to `1` (others of `z` kept). -/
def pt (s t w : Fin m) (z : Fin m → Bool) (j : ℕ) : Fin m → Bool :=
  upd s (decide (1 ≤ j)) (upd t (decide (2 ≤ j)) (upd w (decide (3 ≤ j)) z))

theorem thr_pt {s t w : Fin m} (hst : s ≠ t) (hsw : s ≠ w) (htw : t ≠ w) (z : Fin m → Bool)
    (k j : ℕ) (hj : j ≤ 3) : thrOn ({s, t, w} : Finset (Fin m)) k (pt s t w z j) = decide (k ≤ j) := by
  rw [thrOn_three hst hsw htw]
  simp only [pt, upd_same, upd_ne hst.symm, upd_ne hsw.symm, upd_ne htw.symm]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp

/-- A threshold top output, with its threshold in `{1, 2, 3}`. -/
theorem X_thr {Tt : Finset (Fin m)} {f : BF m} (hf : IsXf Tt f) :
    ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ f = thrOn Tt k := by
  rcases hf with h | h | h
  · exact ⟨3, by omega, le_rfl, h⟩
  · exact ⟨2, by omega, by omega, h⟩
  · exact ⟨1, le_rfl, by omega, h⟩

/-- Three tops listing `Tt`. -/
theorem tops3 {Tt : Finset (Fin m)} (hT : Tt.card = 3) :
    ∃ s t w, s ≠ t ∧ s ≠ w ∧ t ≠ w ∧ Tt = {s, t, w} := by
  obtain ⟨s, t, w, h1, h2, h3, h⟩ := Finset.card_eq_three.1 hT
  exact ⟨s, t, w, h1, h2, h3, h⟩

/-- **No top output is a two-input function of two other top outputs.** -/
theorem X_not_fun2 {Tt : Finset (Fin m)} (hT : Tt.card = 3) {f fa fb : BF m}
    (hf : IsXf Tt f) (ha : IsXf Tt fa) (hb : IsXf Tt fb) (hfa : f ≠ fa) (hfb : f ≠ fb)
    (op : Bool → Bool → Bool) (h : ∀ z, f z = op (fa z) (fb z)) : False := by
  obtain ⟨s, t, w, hst, hsw, htw, rfl⟩ := tops3 hT
  obtain ⟨k, hk1, hk3, rfl⟩ := X_thr hf
  obtain ⟨ka, ha1, ha3, rfl⟩ := X_thr ha
  obtain ⟨kb, hb1, hb3, rfl⟩ := X_thr hb
  have hka : k ≠ ka := fun e => hfa (by rw [e])
  have hkb : k ≠ kb := fun e => hfb (by rw [e])
  have e := fun j (hj : j ≤ 3) => h (pt s t w (fun _ => false) j)
  have e0 := e 0 (by omega)
  have e1 := e 1 (by omega)
  have e2 := e 2 (by omega)
  have e3 := e 3 (by omega)
  simp only [thr_pt hst hsw htw _ _ _ (by omega : (0 : ℕ) ≤ 3), thr_pt hst hsw htw _ _ _
    (by omega : (1 : ℕ) ≤ 3), thr_pt hst hsw htw _ _ _ (by omega : (2 : ℕ) ≤ 3),
    thr_pt hst hsw htw _ _ _ (by omega : (3 : ℕ) ≤ 3)] at e0 e1 e2 e3
  clear h e
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hka' : ka = 1 ∨ ka = 2 ∨ ka = 3 := by omega
  have hkb' : kb = 1 ∨ kb = 2 ∨ kb = 3 := by omega
  rcases hk' with rfl | rfl | rfl <;> rcases hka' with rfl | rfl | rfl <;>
    rcases hkb' with rfl | rfl | rfl <;> simp_all

/-- **Three top outputs do not XOR to a constant** unless two of them coincide. -/
theorem X_xor3 {Tt : Finset (Fin m)} (hT : Tt.card = 3) {f fa fb : BF m}
    (hf : IsXf Tt f) (ha : IsXf Tt fa) (hb : IsXf Tt fb) (c : Bool)
    (h : ∀ z, f z = xor (fa z) (xor c (fb z))) : f = fa ∨ f = fb ∨ fa = fb := by
  obtain ⟨s, t, w, hst, hsw, htw, rfl⟩ := tops3 hT
  obtain ⟨k, hk1, hk3, rfl⟩ := X_thr hf
  obtain ⟨ka, ha1, ha3, rfl⟩ := X_thr ha
  obtain ⟨kb, hb1, hb3, rfl⟩ := X_thr hb
  have e := fun j (hj : j ≤ 3) => h (pt s t w (fun _ => false) j)
  have e0 := e 0 (by omega)
  have e1 := e 1 (by omega)
  have e2 := e 2 (by omega)
  have e3 := e 3 (by omega)
  simp only [thr_pt hst hsw htw _ _ _ (by omega : (0 : ℕ) ≤ 3), thr_pt hst hsw htw _ _ _
    (by omega : (1 : ℕ) ≤ 3), thr_pt hst hsw htw _ _ _ (by omega : (2 : ℕ) ≤ 3),
    thr_pt hst hsw htw _ _ _ (by omega : (3 : ℕ) ≤ 3)] at e0 e1 e2 e3
  clear h e
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hka' : ka = 1 ∨ ka = 2 ∨ ka = 3 := by omega
  have hkb' : kb = 1 ∨ kb = 2 ∨ kb = 3 := by omega
  rcases hk' with rfl | rfl | rfl <;> rcases hka' with rfl | rfl | rfl <;>
    rcases hkb' with rfl | rfl | rfl <;> cases c <;> simp_all

/-- **Mixed difference.** For distinct top outputs `fa, fb` and distinct tops `s, t`,
`fa ⊕ fb ⊕ s ⊕ t` is not `A ⊕ B ⊕ c` with `A` independent of `s` and `B` independent of `t`. -/
theorem X_mixed {Tt : Finset (Fin m)} (hT : Tt.card = 3) {fa fb : BF m} (ha : IsXf Tt fa)
    (hb : IsXf Tt fb) (hab : fa ≠ fb) {s t : Fin m} (hs : s ∈ Tt) (ht : t ∈ Tt) (hst : s ≠ t)
    {A B : BF m} (hA : IndepOf s A) (hB : IndepOf t B) (c : Bool)
    (h : ∀ z, xor (fa z) (fb z) = xor (xor (z s) (z t)) (xor c (xor (A z) (B z)))) : False := by
  obtain ⟨w, hw, hws, hwt⟩ : ∃ w ∈ Tt, w ≠ s ∧ w ≠ t := by
    by_contra hc
    push Not at hc
    have hsub : Tt ⊆ {s, t} := by
      intro x hx
      by_cases h1 : x = s
      · simp [h1]
      · simp [hc x hx h1]
    have := Finset.card_le_card hsub
    have h2 := Finset.card_le_two (a := s) (b := t)
    omega
  rw [tt_eq hT hs ht hw hst (Ne.symm hws) (Ne.symm hwt)] at ha hb
  obtain ⟨ka, ha1, ha3, rfl⟩ := X_thr ha
  obtain ⟨kb, hb1, hb3, rfl⟩ := X_thr hb
  have hk : ka ≠ kb := fun e => hab (by rw [e])
  have key : ∀ β : Bool,
      xor (xor (xor (decide (ka ≤ β.toNat)) (decide (kb ≤ β.toNat)))
        (xor (decide (ka ≤ 1 + β.toNat)) (decide (kb ≤ 1 + β.toNat))))
      (xor (xor (decide (ka ≤ 1 + β.toNat)) (decide (kb ≤ 1 + β.toNat)))
        (xor (decide (ka ≤ 2 + β.toNat)) (decide (kb ≤ 2 + β.toNat)))) = false := by
    intro β
    let y : Bool → Bool → Fin m → Bool := fun a b => upd s a (upd t b (upd w β (fun _ => false)))
    have ev : ∀ a b, xor (thrOn {s, t, w} ka (y a b)) (thrOn {s, t, w} kb (y a b)) =
        xor (decide (ka ≤ a.toNat + b.toNat + β.toNat))
          (decide (kb ≤ a.toNat + b.toNat + β.toNat)) := by
      intro a b
      rw [thrOn_three hst (Ne.symm hws) (Ne.symm hwt), thrOn_three hst (Ne.symm hws) (Ne.symm hwt)]
      simp only [y, upd_same, upd_ne hst.symm, upd_ne hws, upd_ne hwt]
    have hA' : ∀ a b, A (y a b) = A (y false b) := by
      intro a b; simp only [y]; rw [hA, hA]
    have hB' : ∀ a b, B (y a b) = B (y a false) := by
      intro a b
      simp only [y]
      rw [upd_comm hst, upd_comm hst a false, hB, hB]
    have hys : ∀ a b, y a b s = a := fun a b => by simp [y]
    have hyt : ∀ a b, y a b t = b := fun a b => by simp only [y]; rw [upd_ne hst.symm]; simp
    have sum : xor (xor (xor (thrOn {s, t, w} ka (y false false)) (thrOn {s, t, w} kb (y false false)))
        (xor (thrOn {s, t, w} ka (y false true)) (thrOn {s, t, w} kb (y false true))))
      (xor (xor (thrOn {s, t, w} ka (y true false)) (thrOn {s, t, w} kb (y true false)))
        (xor (thrOn {s, t, w} ka (y true true)) (thrOn {s, t, w} kb (y true true)))) = false := by
      rw [h, h, h, h, hys, hys, hys, hys, hyt, hyt, hyt, hyt, hA' true false, hA' true true,
        hB' false true, hB' true true]
      generalize A (y false false) = a0
      generalize A (y false true) = a1
      generalize B (y false false) = b0
      generalize B (y true false) = b1
      cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c <;> rfl
    rw [ev, ev, ev, ev] at sum
    simpa [Nat.add_comm] using sum
  have k0 := key false
  have k1 := key true
  simp only [Bool.toNat_false, Bool.toNat_true] at k0 k1
  have hka' : ka = 1 ∨ ka = 2 ∨ ka = 3 := by omega
  have hkb' : kb = 1 ∨ kb = 2 ∨ kb = 3 := by omega
  rcases hka' with rfl | rfl | rfl <;> rcases hkb' with rfl | rfl | rfl <;> simp_all

end

end Theta
end SortVsCheck
