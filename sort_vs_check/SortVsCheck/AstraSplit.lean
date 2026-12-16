module

public import SortVsCheck.TwoCmpNoShare

@[expose] public section

namespace SortVsCheck.JobCosts
open Cslib.Circuits

private theorem splitSpike_val : ∀ {w : ℕ} (j : Fin w),
    val (fun l : Fin w => decide (l = j)) = 2 ^ (w - 1 - j.val)
  | 0, j => j.elim0
  | w + 1, j => by
    cases j using Fin.lastCases with
    | last =>
      simp [val, Fin.castSucc_ne_last, val_const_false]
    | cast j =>
      have hi := splitSpike_val j
      have hpred : w - j.val = w - 1 - j.val + 1 := by have := j.isLt; omega
      simp only [val, Fin.castSucc_inj, (Fin.castSucc_ne_last j).symm, decide_false,
        Bool.toNat_false, Nat.add_zero, Fin.val_castSucc, Nat.add_sub_cancel]
      rw [hi, hpred, pow_succ]
      omega

/-- Two middle-key coordinates admit three distinct adjacent-comparison tuples
after every other input coordinate is held fixed. -/
theorem twoCmp_middle_three {w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) 2}
    (hC : ComputesTwoCmp w C) {j k : Fin w} (hjk : j < k) :
    ∃ x y z : Fin (3 * w) → Bool,
      (∀ q, q ≠ pos (1 : Fin 3) j → q ≠ pos (1 : Fin 3) k →
        x q = y q ∧ x q = z q) ∧
      C.eval B2 x ≠ C.eval B2 y ∧ C.eval B2 x ≠ C.eval B2 z ∧
      C.eval B2 y ≠ C.eval B2 z := by
  let a : Fin w → Bool := fun l => decide (l = k)
  let b : Fin w → Bool := fun l => decide (l = j)
  let row := fun (m : Fin w → Bool) => ofKeys (fun i : Fin 3 => if i = 1 then m else a)
  let x := row (fun _ => false)
  let y := row a
  let z := row b
  have hpos : 0 < val a := by dsimp [a]; rw [splitSpike_val]; positivity
  have hlt : val a < val b := by
    dsimp [a, b]
    rw [splitSpike_val, splitSpike_val]
    apply (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)))
    have := k.isLt
    have hjv : j.val < k.val := hjk
    omega
  have hkey (m : Fin w → Bool) (i : Fin 3) :
      key (row m) i = if i = 1 then m else a := by
    by_cases hi : i = 1 <;> simp [row, hi, key_ofKeys]
  have hx : C.eval B2 x 0 = false := by
    rw [(hC x).1]
    simp [LE3, x, hkey, val_const_false, hpos.ne']
  have hy : C.eval B2 y 0 = true := by
    rw [(hC y).1]
    simp [LE3, y, hkey]
  have hz : C.eval B2 z 0 = true := by
    rw [(hC z).1]
    simp [LE3, z, hkey, hlt.le]
  have hy' : C.eval B2 y 1 = true := by
    rw [(hC y).2]
    simp [LE3, y, hkey]
  have hz' : C.eval B2 z 1 = false := by
    rw [(hC z).2]
    simp [LE3, z, hkey, not_le_of_gt hlt]
  refine ⟨x, y, z, ?_, ?_, ?_, ?_⟩
  · intro q hqj hqk
    obtain ⟨i, l, rfl⟩ := pos_surjective q
    by_cases hi : i = 1
    · subst i
      have hlj : l ≠ j := fun h => hqj (by rw [h])
      have hlk : l ≠ k := fun h => hqk (by rw [h])
      simp [x, y, z, row, a, b, hlj, hlk]
    · simp [x, y, z, row, hi]
  · intro h
    have h := congrFun h 0
    simp [hx, hy] at h
  · intro h
    have h := congrFun h 0
    simp [hx, hz] at h
  · intro h
    have h := congrFun h 1
    simp [hy', hz'] at h

/-- On a fibre of any two distinct middle-key bits, no Boolean wire can
determine the two comparison outputs. -/
theorem twoCmp_middle_no_bool_factor {w : ℕ}
    {C : Circuit (fullSignature 2 Bool) (3 * w) 2}
    (hC : ComputesTwoCmp w C) {j k : Fin w} (hjk : j < k) :
    ∃ x : Fin (3 * w) → Bool,
      ∀ (g : (Fin (3 * w) → Bool) → Bool) (decode : Bool → Fin 2 → Bool),
        ¬ (∀ z : Fin (3 * w) → Bool,
          (∀ q, q ≠ pos (1 : Fin 3) j → q ≠ pos (1 : Fin 3) k → x q = z q) →
          C.eval B2 z = decode (g z)) := by
  obtain ⟨x, y, z, hf, hxy, hxz, hyz⟩ := twoCmp_middle_three hC hjk
  refine ⟨x, fun g decode h => ?_⟩
  have hX := h x (fun _ _ _ => rfl)
  have hY := h y (fun q hj hk => (hf q hj hk).1)
  have hZ := h z (fun q hj hk => (hf q hj hk).2)
  have collide : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
  rcases collide (g x) (g y) (g z) with he | he | he
  · exact hxy (hX.trans ((congrArg decode he).trans hY.symm))
  · exact hxz (hX.trans ((congrArg decode he).trans hZ.symm))
  · exact hyz (hY.trans ((congrArg decode he).trans hZ.symm))

end SortVsCheck.JobCosts
