import OAIMin.LinearAlgebra.MatrixExponent.Install.Weight
import OAIMin.LinearAlgebra.MatrixExponent.Network
import OAIMin.LinearAlgebra.MatrixExponent.Radix.WideTag
import OAIMin.LinearAlgebra.MatrixExponent.Lookup.Defs
import OAIMin.LinearAlgebra.MatrixExponent.Tagged.Array
import OAIMin.LinearAlgebra.MatrixExponent.Network.Dense
import OAIMin.LinearAlgebra.MatrixExponent.Tagged.SortBack

section
/-! # Products of local weights on named bit indices -/

namespace OAI.LinearAlgebra.MatrixExponent.Install.Weight

variable {F I J A : Type}
variable [Field F]
variable [Fintype I]
variable [Fintype J]
variable [Fintype A]
variable {m n : ℕ}
variable {f : (I → Bool) → F}

theorem dense (F I : Type) [Field F] [Fintype I] (f : (I → Bool) → F) :
    Weight F f (8 * 2 ^ Fintype.card I) := by
  intro a e
  obtain ⟨v, h, hv⟩ := Net.dense a .unit (fun x _ => f (bits a x ∘ e))
  exact ⟨v, by simpa [Fintype.card_congr e, wd] using hv, h⟩

theorem parallel {g : (J → Bool) → F} (h : Weight F f m) (k : Weight F g n) :
    Weight F (fun x => f (x ∘ Sum.inl) * g (x ∘ Sum.inr)) (m + n) := by
  let a := word (Fintype.card I)
  let b := word (Fintype.card J)
  let i : I ≃ slots (word (Fintype.card I)) := Fintype.equivOfCardEq (by simp)
  let j : J ≃ slots (word (Fintype.card J)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, h⟩ := h a i
  obtain ⟨w, hw, k⟩ := k b j
  apply of_layout (a := .pair a b) (i.sumCongr j)
  exact ⟨v + w, Nat.add_le_add hv hw, (h.par k).post (.unit' _)⟩

theorem pull (h : Weight F f m) (e : I → J) :
    Weight F (fun x => f (x ∘ e)) (Fintype.card J + 2 * Fintype.card I + m) := by
  have hp : BNet F (fun x => x ∘ e) (Fintype.card J + 2 * Fintype.card I) := by
    intro a b i j
    rw [Fintype.card_congr i, Fintype.card_congr j, card_slots, card_slots]
    exact project_net F (i ∘ e ∘ j.symm)
  exact hp.weight h

theorem mul {g : (I → Bool) → F} (h : Weight F f m) (k : Weight F g n) :
    Weight F (fun x => f x * g x) (5 * Fintype.card I + m + n) := by
  have hp := (h.parallel k).pull (Sum.elim id id)
  exact hp.mono (by rw [Fintype.card_sum]; omega)

theorem finite_product (f : A → (I → Bool) → F) (h : ∀ a, Weight F (f a) m) :
    Weight F (fun x => ∏ a, f a x)
      (Fintype.card I + Fintype.card A * (5 * Fintype.card I + m)) := by
  classical
  suffices ∀ u : Finset A, Weight F (fun x => ∏ a ∈ u, f a x)
    (Fintype.card I + u.card * (5 * Fintype.card I + m)) from this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul, add_zero]
    intro a e
    rw [Fintype.card_congr e, card_slots]
    exact DNet.discard F a
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    exact ((h a).mul ih).mono (by rw [add_mul]; omega)

end OAI.LinearAlgebra.MatrixExponent.Install.Weight
end

section
/-!
# Sparse assignment

Candidate `i` has six possible links. In each synchronous round an
active candidate takes its first uncontested link, if any. No still
active candidate can subsequently use that target.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

abbrev Candidate (n : ℕ) := Fin (2 * n)
abbrev Link (n : ℕ) := Candidate n × Fin 6
abbrev Status (n : ℕ) := Candidate n × Option (Fin 6)
abbrev Graph (n : ℕ) := Candidate n → Fin 6 → Fin n

variable {n : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Peeling sparse sets

Every reached target accounts for two links when links from retiring
sources are counted twice. This remains valid for parallel links.
Expansion therefore guarantees that at least a third of the sources retire.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {n : ℕ}
variable {g : Graph n}

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Deterministic sparse assignment

Only the activity bits and the six selected-link bits at each candidate
are stored. A retiring candidate takes its first uncontested link.
The invariant forbids every active candidate from hitting an occupied
target, so a later round can never reuse that target.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {n : ℕ}

def active (x : Status n → Bool) : Finset (Candidate n) :=
  Finset.univ.filter (fun i => x (i, none))

variable {g : Graph n}
variable {S : Finset (Candidate n)}
variable {mask : Candidate n → Bool}
variable {x : Status n → Bool}
variable {i j : Candidate n}
variable {k l : Fin 6}

@[simp] theorem mem_active : i ∈ active x ↔ x (i, none) = true := by simp [active]

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Switching the payload after sparse assignment

Keep the activation mask separate from the payload bits, so only the
control bits need to pass through each round of the assignment algorithm.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

abbrev Bus (I J : Type) := I ⊕ (I × J)
abbrev Records (I J : Type) := Bus I J → Bool

variable {I K L J : Type}
variable [Fintype I]
variable [Fintype K]
variable [Fintype L]

def marked (x : Records I J) : Finset I := Finset.univ.filter (fun i => x (.inl i))

@[simp] theorem mem_marked {x : Records I J} {i : I} :
    i ∈ marked x ↔ x (.inl i) = true := by simp [marked]

variable {n : ℕ}
variable (g : Graph n)

def into (i : Fin n) : Finset (Link n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e => g e.1 e.2 = i)

@[simp] theorem mem_into (e : Link n) (i : Fin n) : e ∈ into g i ↔ g e.1 e.2 = i := by
  simp [into]

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Oriented pairs of records

Both ends of a transport carry its identifier and its data. Flipping
the orientation bit must send each marked record to another marked
record. Unambiguous identifiers make the matching unique.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {I J K : Type}

variable [Fintype I]
variable [Fintype K]

namespace Carries

variable {x : Records I J}
variable {y : Records K J}

end Carries
end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Hiding the tags

For lists of distinct payloads, a proposed permutation has exactly one
valid assignment of positional tags. Summing over those tags therefore
works even over a field of positive characteristic.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install
open Tagged

variable {F : Type}
variable [Field F]
variable {a : Wire}
variable {w : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Checking opposite ends of transports

Compare the list of active records with the same list after reversing
orientation. Unmarked slots receive separate addresses. This keeps all
records distinct, so hiding positional tags introduces no multiplicities.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Install

variable {F J : Type}
variable [Field F]
variable [DecidableEq J]
variable {w u N : ℕ}

variable [Fintype J]

end OAI.LinearAlgebra.MatrixExponent.Install
end
