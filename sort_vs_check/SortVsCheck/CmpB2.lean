module

public import SortVsCheck.CompareProps

/-!
# One comparison in `B₂`: where plain Schnorr stops, and the step statement that would repair it

Proved here (no `sorry`, no `native_decide`):

* `LE (w+1)` has only **two** subfunctions on the pair of least-significant bits
  `(a_{w-1}, b_{w-1})` (`le_lsb_agree`, `le_lsb_differ`), so it is **not** in Schnorr's class
  `Q_{2,3}` (`not_three_subfunctions_le_lsb`).  For `LE` itself this is the only failing pair
  (checked for `w ≤ 5` by enumeration, `data/core/STATUS_cmp.md`).
* After fixing `a_0 = a_1 = 1` (`w = 3`), the pair `(b_0, b_1)` has only two subfunctions
  (`le_three_top_fixed`): the coordinator's observation, true, but secondary.
* `CmpB2StepOpen k`: circuit-extraction form of "one more level costs `k` more gates".
  `lower_of_stepOpen`: `CmpB2StepOpen k` gives size `≥ k (w - 1) + 1` for `w ≥ 1`.
  `CmpB2RepairOpen = CmpB2StepOpen 4` (OPEN) gives `TwoKeyCheckerTarget` for every `w`.
  `CmpB2Slope3Open = CmpB2StepOpen 3` (OPEN; the exhaustive local-kill game gives `3w - 2` for
  `w ≤ 4`, see the status file).
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits Cslib.Circuits.Boolean Function

/-! ### Two subfunctions on the least-significant pair -/

section Lsb
variable {w : ℕ}

/-- The position of the last bit of key `i`. -/
abbrev lastPos (i : Fin 2) : Fin (2 * (w + 1)) := pos i (Fin.last w)

private theorem lastPos_ne : (lastPos (w := w) 0) ≠ lastPos 1 := fun h =>
  absurd (pos_injective h).1 (by decide)

private theorem pos_cast_ne_last (i i' : Fin 2) (j : Fin w) :
    (pos i j.castSucc : Fin (2 * (w + 1))) ≠ pos i' (Fin.last w) := fun h =>
  absurd (pos_injective h).2 (Fin.castSucc_lt_last j).ne

/-- `LE` with the last bits of both keys overwritten by `α`, `β`. -/
private theorem le_lsb_formula (x : Fin (2 * (w + 1)) → Bool) (α β : Bool) :
    LE (w + 1) (update (update x (lastPos 0) α) (lastPos 1) β) =
      decide (2 * val (fun j : Fin w => x (pos 0 j.castSucc)) + α.toNat ≤
        2 * val (fun j : Fin w => x (pos 1 j.castSucc)) + β.toNat) := by
  unfold LE
  congr 1
  have e0 : val (key (update (update x (lastPos 0) α) (lastPos 1) β) (0 : Fin 2)) =
      2 * val (fun j : Fin w => x (pos 0 j.castSucc)) + α.toNat := by
    show 2 * val (fun j : Fin w => _) + _ = _
    congr 2
    · refine congrArg val (funext fun j => ?_)
      simp only [key]
      rw [update_of_ne (pos_cast_ne_last 0 1 j), update_of_ne (pos_cast_ne_last 0 0 j)]
    · simp only [key]
      rw [update_of_ne (lastPos_ne), update_self]
  have e1 : val (key (update (update x (lastPos 0) α) (lastPos 1) β) (1 : Fin 2)) =
      2 * val (fun j : Fin w => x (pos 1 j.castSucc)) + β.toNat := by
    show 2 * val (fun j : Fin w => _) + _ = _
    congr 2
    · refine congrArg val (funext fun j => ?_)
      simp only [key]
      rw [update_of_ne (pos_cast_ne_last 1 1 j), update_of_ne (pos_cast_ne_last 1 0 j)]
    · simp only [key]
      rw [update_self]
  rw [e0, e1]

/-- Three of the four constant assignments to the last bit pair give the same subfunction. -/
theorem le_lsb_agree (x : Fin (2 * (w + 1)) → Bool) :
    LE (w + 1) (update (update x (lastPos 0) false) (lastPos 1) false) =
        LE (w + 1) (update (update x (lastPos 0) false) (lastPos 1) true) ∧
    LE (w + 1) (update (update x (lastPos 0) false) (lastPos 1) false) =
        LE (w + 1) (update (update x (lastPos 0) true) (lastPos 1) true) := by
  rw [le_lsb_formula, le_lsb_formula, le_lsb_formula]
  refine ⟨?_, ?_⟩ <;> (apply decide_eq_decide.2; simp <;> omega)

/-- ... and the fourth one, `(a, b) = (1, 0)`, differs. -/
theorem le_lsb_differ :
    ∃ x : Fin (2 * (w + 1)) → Bool,
      LE (w + 1) (update (update x (lastPos 0) false) (lastPos 1) false) ≠
        LE (w + 1) (update (update x (lastPos 0) true) (lastPos 1) false) := by
  refine ⟨fun _ => false, ?_⟩
  rw [le_lsb_formula, le_lsb_formula]
  simp

/-- **Schnorr's hypothesis fails for `LE` itself** at the least-significant pair: no three
assignments to `(a_{w-1}, b_{w-1})` give pairwise distinct subfunctions. -/
theorem not_three_subfunctions_le_lsb :
    ¬ ∃ p : Fin 3 → Bool × Bool, Pairwise fun a b => ∃ x : Fin (2 * (w + 1)) → Bool,
      setPair (LE (w + 1)) (lastPos 0) (lastPos 1) (p a) x ≠
        setPair (LE (w + 1)) (lastPos 0) (lastPos 1) (p b) x := by
  rintro ⟨p, hp⟩
  -- every non-`(true,false)` assignment gives the subfunction of `(false,false)`
  have same : ∀ u : Bool × Bool, u ≠ (true, false) → ∀ x,
      setPair (LE (w + 1)) (lastPos 0) (lastPos 1) u x =
        setPair (LE (w + 1)) (lastPos 0) (lastPos 1) (false, false) x := by
    intro u hu x
    obtain ⟨u1, u2⟩ := u
    have h := le_lsb_agree x
    simp only [setPair]
    cases u1 <;> cases u2
    · rfl
    · exact h.1.symm
    · exact absurd rfl hu
    · exact h.2.symm
  have distinct : ∀ a b : Fin 3, a ≠ b → p a ≠ (true, false) → p b ≠ (true, false) → False := by
    intro a b hab ha hb
    obtain ⟨x, hx⟩ := hp hab
    exact hx ((same _ ha x).trans (same _ hb x).symm)
  by_cases h0 : p 0 = (true, false) <;> by_cases h1 : p 1 = (true, false) <;>
    by_cases h2 : p 2 = (true, false)
  · exact absurd (h0.trans h1.symm) (by
      intro e; obtain ⟨x, hx⟩ := hp (show (0 : Fin 3) ≠ 1 by decide); exact hx (by rw [e]))
  · exact absurd (h0.trans h1.symm) (by
      intro e; obtain ⟨x, hx⟩ := hp (show (0 : Fin 3) ≠ 1 by decide); exact hx (by rw [e]))
  · exact absurd (h0.trans h2.symm) (by
      intro e; obtain ⟨x, hx⟩ := hp (show (0 : Fin 3) ≠ 2 by decide); exact hx (by rw [e]))
  · exact distinct 1 2 (by decide) h1 h2
  · exact absurd (h1.trans h2.symm) (by
      intro e; obtain ⟨x, hx⟩ := hp (show (1 : Fin 3) ≠ 2 by decide); exact hx (by rw [e]))
  · exact distinct 0 2 (by decide) h0 h2
  · exact distinct 0 1 (by decide) h0 h1
  · exact distinct 0 1 (by decide) h0 h1

end Lsb

/-! ### After `a_0 = a_1 = 1` the pair `(b_0, b_1)` has two subfunctions (`w = 3`) -/

/-- `w = 3`, bit order `a₀ a₁ a₂ b₀ b₁ b₂`: with `a₀ = a₁ = 1`, every `(b₀, b₁) ≠ (1, 1)` gives
the constant `false`. -/
theorem le_three_top_fixed :
    ∀ a2 b0 b1 b2 : Bool, (b0 && b1) = false →
      LE 3 (fun i : Fin (2 * 3) => ![true, true, a2, b0, b1, b2] i) = false := by
  decide

/-- ... and `(b₀, b₁) = (1, 1)` gives a nonconstant function: exactly two subfunctions. -/
theorem le_three_top_fixed_one :
    LE 3 (fun i : Fin (2 * 3) => ![true, true, false, true, true, false] i) = true := by
  decide

/-! ### The step statement and its consequence -/

/-- **OPEN (family).** Circuit-extraction form of chain additivity for one comparison: from any
`B₂` circuit for `LE (w+1)` one can extract a circuit for `LE w` with `k` fewer gates. -/
def CmpB2StepOpen (k : ℕ) : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ C : Circuit (fullSignature 2 Bool) (2 * (w + 1)) 1, ComputesLE (w + 1) C →
    ∃ C' : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesLE w C' ∧ C'.size + k ≤ C.size

/-- **OPEN.** The repaired induction for one comparison: `k = 4` (target `4w - 3`). -/
def CmpB2RepairOpen : Prop := CmpB2StepOpen 4

/-- **OPEN.** The slope-3 intermediate (`3w - 2`), supported by the exhaustive local-kill game
for `w ≤ 4` (`data/core/STATUS_cmp.md`). -/
def CmpB2Slope3Open : Prop := CmpB2StepOpen 3

/-- A step statement with slope `k` and the proved base `1 ≤ size (LE 1)` give the lower bound
`k (w - 1) + 1` for every `w ≥ 1`. -/
theorem lower_of_stepOpen {k : ℕ} (h : CmpB2StepOpen k) :
    ∀ w : ℕ, 1 ≤ w → ∀ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesLE w C →
      k * (w - 1) + 1 ≤ C.size := by
  intro w hw
  induction w, hw using Nat.le_induction with
  | base =>
    intro C hC
    have := cmpLowerAt_four_one C hC
    simpa using this
  | succ n hn ih =>
    intro C hC
    obtain ⟨C', hC', hs⟩ := h n hn C hC
    have := ih C' hC'
    have e : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [e, Nat.mul_succ]
    omega

/-- The repaired induction would prove `TwoKeyCheckerTarget` for every `w`. -/
theorem cmpLowerOpen_four_of_repair (h : CmpB2RepairOpen) : CmpLowerOpen (fun w => 4 * w - 3) := by
  intro w C hC
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · have := lower_of_stepOpen h w hw C hC
    show 4 * w - 3 ≤ C.size
    omega

theorem lower_three_of_slope3 (h : CmpB2Slope3Open) :
    ∀ w : ℕ, 1 ≤ w → ∀ C : Circuit (fullSignature 2 Bool) (2 * w) 1, ComputesLE w C →
      3 * (w - 1) + 1 ≤ C.size := lower_of_stepOpen h

#print axioms le_lsb_agree
#print axioms le_lsb_differ
#print axioms not_three_subfunctions_le_lsb
#print axioms le_three_top_fixed
#print axioms lower_of_stepOpen
#print axioms cmpLowerOpen_four_of_repair

end SortVsCheck
