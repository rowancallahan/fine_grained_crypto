module

public import SortVsCheck.Defs
public import Mathlib.Data.Rat.Init
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith

/-!
# Second specification: fine-grained one-way and trapdoor functions (definitions only)

Everything is a circuit and security is a size gap between honest parties (size `≤ s`) and
attackers (size `≤ S`), so the definitions make sense whether or not `P = NP`.

Probabilities are over uniform bit strings and are written as counts:
"probability at most `ε`" is `(number of good outcomes) ≤ ε * (number of outcomes)`.
Concatenated inputs `(a, b)` are `Fin.append a b`.
-/

@[expose] public section

namespace SortVsCheck.FineGrained

open Cslib.Circuits

variable {σ : Signature} (I : Interpretation σ Bool)

/-- First `a` bits of a string of `a + b` bits. -/
def left {a b : ℕ} (v : Fin (a + b) → Bool) : Fin a → Bool := fun i => v (Fin.castAdd b i)

/-- Last `b` bits of a string of `a + b` bits. -/
def right {a b : ℕ} (v : Fin (a + b) → Bool) : Fin b → Bool := fun i => v (Fin.natAdd a i)

/-! ## One-way functions -/

/-- The attacker `A` inverts `f` at `x`: it finds some preimage of `f x`. -/
def Inverts {ℓx ℓy : ℕ} (f : Circuit σ ℓx ℓy) (A : Circuit σ ℓy ℓx) (x : Fin ℓx → Bool) : Prop :=
  f.eval I (A.eval I (f.eval I x)) = f.eval I x

instance {ℓx ℓy : ℕ} (f : Circuit σ ℓx ℓy) (A : Circuit σ ℓy ℓx) (x : Fin ℓx → Bool) :
    Decidable (Inverts I f A x) := by
  unfold Inverts; infer_instance

/-- **Security of a one-way function.** Every attacker circuit of size at most `S` inverts `f`
on at most an `ε` fraction of the `2 ^ ℓx` inputs. -/
def OneWaySecure {ℓx ℓy : ℕ} (f : Circuit σ ℓx ℓy) (S : ℕ) (ε : ℚ) : Prop :=
  ∀ A : Circuit σ ℓy ℓx, A.size ≤ S →
    ((Finset.univ.filter fun x => Inverts I f A x).card : ℚ) ≤ ε * 2 ^ ℓx

/-- **Fine-grained one-way function** at one input length: computable with `s` gates, not
invertible with `S` gates except with probability `ε`. -/
def IsOneWay {ℓx ℓy : ℕ} (f : Circuit σ ℓx ℓy) (s S : ℕ) (ε : ℚ) : Prop :=
  f.size ≤ s ∧ OneWaySecure I f S ε

/-! ## Trapdoor functions -/

/-- The three circuits of a trapdoor function. `gen : r ↦ (pk, td)`, `f : (pk, x) ↦ y`,
`inv : (td, y) ↦ x'`. -/
structure Trapdoor (σ : Signature) (ℓr ℓpk ℓtd ℓx ℓy : ℕ) where
  gen : Circuit σ ℓr (ℓpk + ℓtd)
  f : Circuit σ (ℓpk + ℓx) ℓy
  inv : Circuit σ (ℓtd + ℓy) ℓx

variable {ℓr ℓpk ℓtd ℓx ℓy : ℕ} (T : Trapdoor σ ℓr ℓpk ℓtd ℓx ℓy)

/-- Public key generated from randomness `r`. -/
def Trapdoor.pk (r : Fin ℓr → Bool) : Fin ℓpk → Bool := left (T.gen.eval I r)

/-- Trapdoor generated from randomness `r`. -/
def Trapdoor.td (r : Fin ℓr → Bool) : Fin ℓtd → Bool := right (T.gen.eval I r)

/-- `F pk x`. -/
def Trapdoor.F (pk : Fin ℓpk → Bool) (x : Fin ℓx → Bool) : Fin ℓy → Bool :=
  T.f.eval I (Fin.append pk x)

/-- `Inv td y`. -/
def Trapdoor.Inv (td : Fin ℓtd → Bool) (y : Fin ℓy → Bool) : Fin ℓx → Bool :=
  T.inv.eval I (Fin.append td y)

/-- **Correctness.** For every `r` and `x`, with `(pk, td) = Gen r`:
`F pk (Inv td (F pk x)) = F pk x`. -/
def Trapdoor.Correct : Prop :=
  ∀ r x, T.F I (T.pk I r) (T.Inv I (T.td I r) (T.F I (T.pk I r) x)) = T.F I (T.pk I r) x

/-- The attacker `A : (pk, y) ↦ x'` wins on `(r, x)`: `F pk (A pk (F pk x)) = F pk x`. -/
def Trapdoor.Wins (A : Circuit σ (ℓpk + ℓy) ℓx) (r : Fin ℓr → Bool) (x : Fin ℓx → Bool) : Prop :=
  T.F I (T.pk I r) (A.eval I (Fin.append (T.pk I r) (T.F I (T.pk I r) x))) = T.F I (T.pk I r) x

instance (A : Circuit σ (ℓpk + ℓy) ℓx) (r : Fin ℓr → Bool) (x : Fin ℓx → Bool) :
    Decidable (T.Wins I A r x) := by
  unfold Trapdoor.Wins; infer_instance

/-- **Security.** Every attacker of size at most `S` wins on at most an `ε` fraction of the
`2 ^ (ℓr + ℓx)` pairs `(r, x)`. -/
def Trapdoor.Secure (S : ℕ) (ε : ℚ) : Prop :=
  ∀ A : Circuit σ (ℓpk + ℓy) ℓx, A.size ≤ S →
    ((Finset.univ.filter fun p : (Fin ℓr → Bool) × (Fin ℓx → Bool) => T.Wins I A p.1 p.2).card : ℚ)
      ≤ ε * 2 ^ (ℓr + ℓx)

/-- **Fine-grained trapdoor function** at one parameter choice: honest size `s`, attacker size
`S`, error `ε`. -/
def Trapdoor.IsFineGrained (s S : ℕ) (ε : ℚ) : Prop :=
  T.gen.size ≤ s ∧ T.f.size ≤ s ∧ T.inv.size ≤ s ∧ T.Correct I ∧ T.Secure I S ε

/-! ## Families and the fine-grained gap -/

/-- The attacker budget exceeds the honest budget by a fixed power:
`S k ≥ (s k) ^ (1 + p / q)`, written without roots as `(s k) ^ (q + p) ≤ (S k) ^ q`. -/
def PolynomialGap (s S : ℕ → ℕ) (p q : ℕ) : Prop :=
  0 < p ∧ 0 < q ∧ ∀ k, s k ^ (q + p) ≤ S k ^ q

/-- A family of fine-grained trapdoor functions, one per security parameter `k`. -/
def IsFineGrainedTrapdoorFamily {ℓr ℓpk ℓtd ℓx ℓy : ℕ → ℕ}
    (T : ∀ k, Trapdoor σ (ℓr k) (ℓpk k) (ℓtd k) (ℓx k) (ℓy k)) (s S : ℕ → ℕ) (ε : ℕ → ℚ) : Prop :=
  ∀ k, (T k).IsFineGrained I (s k) (S k) (ε k)

/-- A family of fine-grained one-way functions. -/
def IsFineGrainedOneWayFamily {ℓx ℓy : ℕ → ℕ} (f : ∀ k, Circuit σ (ℓx k) (ℓy k))
    (s S : ℕ → ℕ) (ε : ℕ → ℚ) : Prop :=
  ∀ k, IsOneWay I (f k) (s k) (S k) (ε k)

/-! ## Test: the identity function is not one-way -/

/-- The identity (zero gates) is inverted everywhere by the zero-gate identity attacker, so it
is not secure for any attacker budget and any `ε < 1`. -/
theorem identity_not_oneWay (ℓ S : ℕ) (ε : ℚ) (hε : ε < 1) :
    ¬ OneWaySecure I (Circuit.id σ ℓ) S ε := by
  intro h
  have h1 := h (Circuit.id σ ℓ) (Nat.zero_le _)
  have hall : (Finset.univ.filter fun x : Fin ℓ → Bool =>
      Inverts I (Circuit.id σ ℓ) (Circuit.id σ ℓ) x) = Finset.univ := by
    ext x; simp [Inverts]
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
  have hpos : (0 : ℚ) < 2 ^ ℓ := by positivity
  push_cast at h1
  nlinarith

end SortVsCheck.FineGrained
