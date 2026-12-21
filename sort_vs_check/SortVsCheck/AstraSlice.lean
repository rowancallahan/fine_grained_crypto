module

/-! Boolean facts for the interior five-loss argument. The four masks
encode the slices a, b, a AND b and a OR b of middle output bits. -/

@[expose] public section
namespace SortVsCheck.AstraSlice

def eval (t : Fin 16) (a b : Bool) : Bool :=
  (t.val / 2^(2*a.toNat+b.toNat)) % 2 == 1

def three (upper : Bool) (i : Fin 3) (a b : Bool) : Bool :=
  if i == 0 then a else if i == 1 then b else
    if upper then a || b else a && b

def bit (r a b : Bool) := if r then b else a

/-- Either output and its XOR with either literal have two slices
that no single fixed bit of the pair can distinguish. -/
theorem two_slices :
    ∀ upper r mask : Bool, ∀ t : Fin 16,
    ∃ i : Fin 3, ∃ a b c d : Bool, eval t a b = eval t c d ∧
      xor (three upper i a b) (mask && bit r a b) ≠
      xor (three upper i c d) (mask && bit r c d) := by
  decide +kernel

/-- An essential binary operator with no constant row is parity up to sign. -/
theorem reader_parity :
    ∀ t : Fin 16, (∀ a, eval t a false ≠ eval t a true) →
      (∃ b, eval t false b ≠ eval t true b) →
      ∃ e, ∀ a b, eval t a b = xor e (xor a b) := by
  decide +kernel

/-- If nonconstant parents can give both constant results on different
domains, the operator must be parity up to sign. -/
theorem two_constant_results :
    ∀ t : Fin 16, (∀ c : Bool, (∀ a, ∃ b, eval t a b = c) ∧
      (∀ b, ∃ a, eval t a b = c)) →
      ∃ e, ∀ a b, eval t a b = xor e (xor a b) := by
  decide +kernel

end SortVsCheck.AstraSlice
