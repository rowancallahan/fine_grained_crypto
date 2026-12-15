import OAIMin.LinearAlgebra.MatrixExponent.Coloring.VectorSort
import OAIMin.LinearAlgebra.MatrixExponent.Coloring.Shift

section
/-! # Ripple-carry addition of addresses modulo `2^n` -/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

private abbrev args (n : ℕ) := Wire.pair .bit (.pair (word n) (word n))
private abbrev two := Wire.pair .bit .bit

private def full (x : Val (.pair .bit two)) : Val two :=
  let k := x.1.toNat + x.2.1.toNat + x.2.2.toNat
  (decide (k % 2 = 1), decide (2 ≤ k))

private theorem full_sum (b p q : Bool) :
    b.toNat + p.toNat + q.toNat = (full (b, p, q)).1.toNat + 2 * (full (b, p, q)).2.toNat := by
  cases b <;> cases p <;> cases q <;> decide

private def addBits : (n : ℕ) → Val (args n) → Val (word n)
  | 0, _ => ()
  | n + 1, x =>
    let z := full (x.1, x.2.1.1, x.2.2.1)
    (z.1, addBits n (z.2, x.2.1.2, x.2.2.2))

private theorem add_value (n : ℕ) (b : Bool) (x y : Val (word n)) :
    ∃ k, b.toNat + Lookup.value n x + Lookup.value n y =
      Lookup.value n (addBits n (b, x, y)) + k * 2 ^ n := by
  induction n generalizing b with
  | zero => exact ⟨b.toNat, by simp [Lookup.value]⟩
  | succ n ih =>
    let z := full (b, x.1, y.1)
    obtain ⟨k, hk⟩ := ih z.2 x.2 y.2
    refine ⟨k, ?_⟩
    simp only [Lookup.value, addBits, pow_succ, ← mul_assoc]
    have := full_sum b x.1 y.1
    unfold z at hk
    omega

variable (F : Type)
variable [Field F]

private theorem addBits_net (n : ℕ) : DNet F (args n) (word n) (addBits n) (256 * n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih =>
    have gate : DNet F (.pair .bit two) two full 256 := by
      obtain ⟨m, hm, hle⟩ := Net.dense (.pair .bit two) two (fun x y => if full x = y then (1 : F) else 0)
      exact ⟨m, hle, hm⟩
    have r := ((Rewire.id .bit).par (.middle .bit (word n) .bit (word n))).comp (.assoc' _ _ _)
    exact ((gate.plug ih).pre r).mono (by omega)

theorem numeric_add (n : ℕ) :
    Circuit F (.pair (.addr n) (.addr n)) (.addr n) (fun x => x.1 + x.2) (10000 * (1 + n)) := by
  have seed := ((Lookup.const_net F .bit false).par (DNet.id F (.pair (word n) (word n)))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  have h := seed.comp (addBits_net F n)
  apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 10000 * (1 + n)) (by simp [wd]; omega))
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_pair, ← code_addr]
  congr 1
  apply Fin.ext
  change Lookup.value n (addBits n (false, x)) = (Lookup.value n x.1 + Lookup.value n x.2) % 2 ^ n
  obtain ⟨k, hk⟩ := add_value n false x.1 x.2
  simp only [Bool.toNat_false, zero_add] at hk
  rw [hk, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Control.value_lt ..)]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-!
# A circuit for alternating colours

Keep the orbit minimum and the next pointer at every position.
Two gathers and a pointwise minimum double the range in one step.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable (F : Type)
variable [Field F]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section
/-!
# Computing balanced edge splits

Sort edges by endpoint and activity. At every active edge, use the
inverse order to find its rank, pair neighboring ranks, and retrieve
the partner. The two resulting arrays determine the colouring.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable (F : Type)
variable [Field F]

theorem cheap_select (n : ℕ) :
    Cheap F 0 n (.pair (.pair (.addr n) (.addr n)) .bit) (.addr n)
      (fun x => if x.2 then x.1.1 else x.1.2) 3 :=
  ⟨_, numeric_select F n, by
    simp only [Format.width_pair, Format.width_addr]
    rw [Format.width_bit]; ring_nf; omega⟩

end OAI.LinearAlgebra.MatrixExponent.Coloring
end
