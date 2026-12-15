module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Basic

/-!
# Cell `(3,3)` THETA: classification of binary Boolean operations
-/

@[expose] public section

namespace SortVsCheck
namespace Theta

theorem op_trichotomy (h : Bool → Bool → Bool) :
    (∃ b' : Bool, ∀ x y, h x y = xor x (xor b' y)) ∨ (∃ β : Bool, h false β = h true β) ∨
      (∃ k : Bool, ∀ x y, h x y = xor x k) := by
  revert h; decide

theorem op_classify (op : Bool → Bool → Bool) :
    (∃ φ : Bool → Bool, ∀ a b, op a b = φ a) ∨ (∃ φ : Bool → Bool, ∀ a b, op a b = φ b) ∨
      (∃ k : Bool, ∀ a b, op a b = xor (xor a b) k) ∨
      (∃ x0 y0 k : Bool, ∀ a b, op a b = xor k (decide (a = x0 ∧ b = y0))) := by
  revert op; decide

end Theta
end SortVsCheck
