import OAIMin.LinearAlgebra.MatrixExponent.Install.Products
import OAIMin.LinearAlgebra.MatrixExponent.Tagged.SortBack
import Mathlib.Data.List.OfFn

section
/-!
# Matching uniquely addressed messages

The active and direction bits precede the payload and identifier.
Only the two flags and the identifier are sent through the ordinary
sorting network. Reversing active directions must permute the full
records, so both ends carry identical data.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.Messages

abbrev row (H w : ℕ) := word (H + w + 2)

def identifier (H : ℕ) : (w : ℕ) → Val (word (H + w)) → Val (word H)
  | 0, x => x
  | w + 1, x => identifier H w x.2

def header (H w : ℕ) (x : Val (row H w)) : Val (word (H + 2)) :=
  (x.1, x.2.1, identifier H w x.2.2)

def reverse (H w : ℕ) (x : Val (row H w)) : Val (row H w) :=
  (x.1, if x.1 then !x.2.1 else x.2.1, x.2.2)

theorem reverse_involutive (H w : ℕ) : Function.Involutive (reverse H w) := by
  rintro ⟨_ | _, b, y⟩ <;> simp [reverse]

variable (F : Type)
variable [Field F]

theorem reverse_net (H w : ℕ) : DNet F (row H w) (row H w) (reverse H w) (H + w + 6) := by
  have gate := DNet.table F (.pair .bit .bit) .bit
    (fun x => if x.1 then !x.2 else x.2) (by decide)
  have t := ((DNet.fst F .bit .bit).pair gate).par (DNet.id F (word (H + w)))
  exact ((t.pre (.assoc' _ _ _)).post (.assoc _ _ _)).mono (by simp [wd]; omega)

end OAI.LinearAlgebra.MatrixExponent.Transcript.Messages
end

section
/-!
# Equality links implemented by packets

Select the headers and their pairing before reading payloads. Once
those headers are checked, the global permutation test imposes exactly
the indicated bit equalities between opposite ends of each active key.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.Messages

def appendWord (H : ℕ) : (w : ℕ) → Val (word w) → Val (word H) → Val (word (H + w))
  | 0, _, a => a
  | w + 1, x, a => (x.1, appendWord H w x.2 a)

def assemble {H w : ℕ} (a : Val (word (H + 2))) (v : Val (word w)) : Val (row H w) :=
  (a.1, a.2.1, appendWord H w v a.2.2)

def opposite {H : ℕ} (a : Val (word (H + 2))) : Val (word (H + 2)) :=
  (a.1, if a.1 then !a.2.1 else a.2.1, a.2.2)

theorem header_assemble {H w : ℕ} (a : Val (word (H + 2))) (v : Val (word w)) :
    header H w (assemble a v) = a := by
  suffices identifier H w (appendWord H w v a.2.2) = a.2.2 by
    exact Prod.ext rfl (Prod.ext rfl this)
  induction w with
  | zero => rfl
  | succ w ih => exact ih v.2

theorem reverse_assemble {H w : ℕ} (a : Val (word (H + 2))) (v : Val (word w)) :
    reverse H w (assemble a v) = assemble (opposite a) v := rfl

theorem assemble_injective {H w : ℕ} (a : Val (word (H + 2))) :
    Function.Injective (assemble (w := w) a) := by
  suffices Function.Injective (fun x => appendWord H w x a.2.2) from
    fun _ _ h => this (congrArg (fun k => k.2.2) h)
  induction w with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ w ih =>
    intro x y h
    change (x.1, appendWord H w x.2 a.2.2) = (y.1, appendWord H w y.2 a.2.2) at h
    exact Prod.ext (Prod.mk.inj h).1 (ih (Prod.mk.inj h).2)

namespace Delivery
variable {j H w : ℕ}
variable (p : Delivery j H)

variable {A : Type}
variable (tap : Fin (2 ^ j) → slots (word w) → A)

end Delivery
end OAI.LinearAlgebra.MatrixExponent.Transcript.Messages
end
