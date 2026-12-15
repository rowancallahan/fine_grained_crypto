import Mathlib.Data.Nat.Bitwise
open Nat
#check @Nat.and_two_pow_sub_one_eq_mod
#check @Nat.and_pow_two_sub_one_eq_mod
#check @Nat.land_two_pow_sub_one_eq_mod
example (x : Nat) (hz : x % 2 = 0) : (x &&& 255) % 2 = 0 := by
  have : x &&& 255 = x % 256 := by
    have := Nat.and_two_pow_sub_one_eq_mod x 8
    simpa using this
  omega
