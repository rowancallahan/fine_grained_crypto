module

public import SortVsCheck.TwoKey

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

def sel4 (a b c d : Bool) : Fin 4 → Bool
  | 0 => a | 1 => b | 2 => c | 3 => d

def sel5 (a b c d e : Bool) : Fin 5 → Bool
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

def sel6 (a b c d e f : Bool) : Fin 6 → Bool
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f

def mk2 (g00 g01 g10 g11 : Bool) (x y : Bool) : Bool :=
  bif x then (bif y then g11 else g10) else (bif y then g01 else g00)

def Check (w q : Bool → Bool → Bool → Bool → Bool) : Prop :=
  ∀ (p r : Fin 4), p < r → ∀ (c00 c01 c10 c11 g00 g01 g10 g11 : Bool) (i1 i2 : Fin 5),
    (∃ a b c d : Bool, w a b c d ≠ mk2 g00 g01 g10 g11
        (sel5 a b c d (mk2 c00 c01 c10 c11 (sel4 a b c d p) (sel4 a b c d r)) i1)
        (sel5 a b c d (mk2 c00 c01 c10 c11 (sel4 a b c d p) (sel4 a b c d r)) i2)) ∨
    ∀ (h00 h01 h10 h11 : Bool) (j1 j2 : Fin 6),
      ∃ a b c d : Bool, q a b c d ≠ mk2 h00 h01 h10 h11
        (sel6 a b c d (mk2 c00 c01 c10 c11 (sel4 a b c d p) (sel4 a b c d r)) (w a b c d) j1)
        (sel6 a b c d (mk2 c00 c01 c10 c11 (sel4 a b c d p) (sel4 a b c d r)) (w a b c d) j2)

def F1 : Bool → Bool → Bool → Bool → Bool := fun _ b c d => b && (d || c)
def G1 : Bool → Bool → Bool → Bool → Bool := fun _ b c d => d || (b && !c)

theorem check1 : Check F1 G1 := by
  unfold Check F1 G1 sel4 sel5 sel6 mk2
  decide +kernel

end SortVsCheck
