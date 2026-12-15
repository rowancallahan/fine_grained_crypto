module

public import SortVsCheck.Place2
public import SortVsCheck.MuxBound
public import SortVsCheck.Relative

/-!
# PLACE contains MUX: a `(2^b - 1) t` lower bound

`n = 2^b`, key width `w = b + t`.  Substitute for the PLACE inputs: key `i` is the `b`-bit prefix
`i XOR a` (each bit a literal of the address `a`) followed by the payload `d_i`; the advice rank
of key `i` is `i XOR a`.  This satisfies the promise for every `(d, a)`, and the sorted output
position `0` is the key of rank `0`, namely key `a`, whose payload is `d_a`.  Restricting
(`place2_restrict_circuit`) to the `t` payload bits of output position `0` gives a `MUX(2^b, t)`
circuit, so `mux_size_add_ge` applies.

* `place_ge_mux`: `IsPlace b C → 2^b * t ≤ C.size + t` (for `1 ≤ b`).
* `place_ge_mux'`: `(2^b - 1) * t ≤ C.size`.
* `sorter_ge_mux`: the same for sorters of `2^b` keys of width `b + t`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

namespace PlaceMux

/-- Prefix bits of key `i`: bit `j` is `bit (b-1-j)` of `i` xor the address bit. -/
def pre (b t : ℕ) (y : Fin (2 ^ b * t + b) → Bool) (i : Fin (2 ^ b)) : Fin b → Bool :=
  fun j => xor ((i : ℕ).testBit (b - 1 - j))
    (y (Fin.natAdd (2 ^ b * t) ⟨b - 1 - j, by have := j.isLt; omega⟩))

/-- The substitution. -/
def E (b t : ℕ) (y : Fin (2 ^ b * t + b) → Bool) : Fin (2 ^ b * (b + t) + 2 ^ b * b) → Bool :=
  Fin.append
    (ofKeys fun i : Fin (2 ^ b) =>
      (Fin.append (pre b t y i) (fun c : Fin t => y (Fin.castAdd b (pos i c))) : Fin (b + t) → Bool))
    (ofKeys fun i : Fin (2 ^ b) => pre b t y i)

theorem E_triv (b t : ℕ) (p : Fin (2 ^ b * (b + t) + 2 ^ b * b)) :
    Triv (fun y => E b t y p) := by
  induction p using Fin.addCases with
  | left p =>
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    simp only [E, Fin.append_left, ofKeys_pos]
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, pre]
      exact Or.inr ⟨_, _, rfl⟩
    | right c =>
      simp only [Fin.append_right]
      exact Or.inr ⟨Fin.castAdd b (pos i c), false, by funext y; simp⟩
  | right q =>
    obtain ⟨i, j, rfl⟩ := pos_surjective q
    simp only [E, Fin.append_right, ofKeys_pos, pre]
    exact Or.inr ⟨_, _, rfl⟩

theorem xor_inj {x y a : ℕ} (h : x ^^^ a = y ^^^ a) : x = y := by
  simpa [Nat.xor_assoc] using congrArg (· ^^^ a) h

theorem pre_mux (b t : ℕ) (d : Fin (2 ^ b * t) → Bool) (a i : Fin (2 ^ b)) :
    pre b t (muxInput b d a) i = binTag b ((i : ℕ) ^^^ (a : ℕ)) := by
  funext j
  simp only [pre, muxInput, Fin.append_right, addrBits, binTag, Nat.testBit_xor]

theorem key_E (b t : ℕ) (d : Fin (2 ^ b * t) → Bool) (a i : Fin (2 ^ b)) :
    key (placeKeys (E b t (muxInput b d a))) i =
      Fin.append (binTag b ((i : ℕ) ^^^ (a : ℕ))) (key d i) := by
  have : placeKeys (E b t (muxInput b d a)) = ofKeys fun i : Fin (2 ^ b) =>
      (Fin.append (pre b t (muxInput b d a) i)
        (fun c : Fin t => muxInput b d a (Fin.castAdd b (pos i c))) : Fin (b + t) → Bool) := by
    funext p; simp [placeKeys, E]
  rw [this, key_ofKeys, pre_mux]
  congr 1
  funext c; simp [muxInput, key]

theorem rank_E (b t : ℕ) (d : Fin (2 ^ b * t) → Bool) (a i : Fin (2 ^ b)) :
    placeRank (E b t (muxInput b d a)) i = (i : ℕ) ^^^ (a : ℕ) := by
  have : placeAdvice (E b t (muxInput b d a)) = ofKeys fun i : Fin (2 ^ b) =>
      pre b t (muxInput b d a) i := by
    funext p; simp [placeAdvice, E]
  unfold placeRank
  rw [this, key_ofKeys, pre_mux, val_binTag]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow i.isLt a.isLt)

theorem val_key_E (b t : ℕ) (d : Fin (2 ^ b * t) → Bool) (a i : Fin (2 ^ b)) :
    val (key (placeKeys (E b t (muxInput b d a))) i) =
      ((i : ℕ) ^^^ (a : ℕ)) * 2 ^ t + val (key d i) := by
  rw [key_E, val_append, val_binTag]
  rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow i.isLt a.isLt)]

theorem promise_E (b t : ℕ) (d : Fin (2 ^ b * t) → Bool) (a : Fin (2 ^ b)) :
    PlacePromise (E b t (muxInput b d a)) := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · rw [rank_E]; exact Nat.xor_lt_two_pow i.isLt a.isLt
  · rw [rank_E, rank_E] at h
    exact Fin.ext (xor_inj h)
  · rw [rank_E, rank_E] at h
    rw [val_key_E, val_key_E]
    have := val_lt (key d i)
    have h2 : ((i : ℕ) ^^^ (a : ℕ)) * 2 ^ t + val (key d i) ≤ ((j : ℕ) ^^^ (a : ℕ)) * 2 ^ t := by
      calc _ ≤ ((i : ℕ) ^^^ (a : ℕ)) * 2 ^ t + 2 ^ t := by omega
        _ = (((i : ℕ) ^^^ (a : ℕ)) + 1) * 2 ^ t := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h
    omega

theorem out_E (b t : ℕ) {C : Circuit (fullSignature 2 Bool) (2 ^ b * (b + t) + 2 ^ b * b) (2 ^ b * (b + t))}
    (hC : IsPlace b C) (d : Fin (2 ^ b * t) → Bool) (a : Fin (2 ^ b)) (j : Fin t) :
    C.eval B2 (E b t (muxInput b d a)) (pos ⟨0, Nat.two_pow_pos b⟩ (Fin.natAdd b j)) =
      d (pos a j) := by
  obtain ⟨⟨π, hπ⟩, hs⟩ := hC _ (promise_E b t d a)
  set O := C.eval B2 (E b t (muxInput b d a))
  set i0 : Fin (2 ^ b) := ⟨0, Nat.two_pow_pos b⟩
  have h1 := hs i0 (π.symm a) (Fin.zero_le _)
  rw [hπ i0, hπ (π.symm a), val_key_E, Equiv.apply_symm_apply, val_key_E] at h1
  have h2 := val_lt (key d a)
  have h3 : ((π i0 : ℕ) ^^^ (a : ℕ)) = 0 := by
    by_contra hne
    have : 1 ≤ ((π i0 : ℕ) ^^^ (a : ℕ)) := Nat.one_le_iff_ne_zero.2 hne
    have h4 : 2 ^ t ≤ ((π i0 : ℕ) ^^^ (a : ℕ)) * 2 ^ t := by nlinarith [Nat.one_le_two_pow (n := t)]
    simp only [Nat.xor_self, zero_mul, zero_add] at h1
    omega
  have h5 : π i0 = a := by
    apply Fin.ext
    have : ((π i0 : ℕ) ^^^ (a : ℕ)) = (a : ℕ) ^^^ (a : ℕ) := by rw [h3, Nat.xor_self]
    exact xor_inj this
  have h6 := congrFun (hπ i0) (Fin.natAdd b j)
  rw [h5, key_E] at h6
  have : key O i0 (Fin.natAdd b j) = O (pos i0 (Fin.natAdd b j)) := rfl
  rw [← this, h6, Fin.append_right]; rfl

theorem not_triv (b t : ℕ) (hb : 1 ≤ b)
    {C : Circuit (fullSignature 2 Bool) (2 ^ b * (b + t) + 2 ^ b * b) (2 ^ b * (b + t))}
    (hC : IsPlace b C) (j : Fin t) :
    ¬Triv (fun y => C.eval B2 (E b t y) (pos ⟨0, Nat.two_pow_pos b⟩ (Fin.natAdd b j))) := by
  intro hT
  have hn : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
  let a0 : Fin (2 ^ b) := ⟨0, by omega⟩
  let a1 : Fin (2 ^ b) := ⟨1, hn⟩
  have hne : pos a0 j ≠ pos a1 j := fun h => by
    have := (pos_eq_iff.1 h).1
    simp [a0, a1, Fin.ext_iff] at this
  have key : ∀ (d : Fin (2 ^ b * t) → Bool) (a : Fin (2 ^ b)), (fun y => C.eval B2 (E b t y) (pos a0 (Fin.natAdd b j))) (muxInput b d a)
      = d (pos a j) := fun d a => out_E b t hC d a j
  rcases hT with ⟨c, hc⟩ | ⟨i, c, hc⟩
  · have h1 := key (fun _ => false) a0
    have h2 := key (fun _ => true) a0
    rw [hc] at h1 h2
    simp at h1 h2
    rw [h1] at h2; simp at h2
  · have hk : ∀ (d : Fin (2 ^ b * t) → Bool) (a : Fin (2 ^ b)), xor c (muxInput b d a i) = d (pos a j) := fun d a => by
      have := key d a
      rw [hc] at this; exact this
    induction i using Fin.addCases with
    | left p =>
      have e1 := hk (Function.update (fun _ => false) (pos a0 j) true) a0
      have e2 := hk (Function.update (fun _ => false) (pos a0 j) true) a1
      simp only [muxInput, Fin.append_left] at e1 e2
      rw [e1] at e2
      simp [Function.update, hne.symm] at e2
    | right k =>
      have e1 := hk (fun _ => false) a0
      have e2 := hk (fun _ => true) a0
      simp only [muxInput, Fin.append_right] at e1 e2
      rw [e1] at e2; simp at e2

end PlaceMux

/-- **PLACE contains MUX.**  Every PLACE circuit with `2^b` keys of width `b + t` has
`2^b * t ≤ size + t`. -/
theorem place_ge_mux {b t : ℕ} (hb : 1 ≤ b)
    (C : Circuit (fullSignature 2 Bool) (2 ^ b * (b + t) + 2 ^ b * b) (2 ^ b * (b + t)))
    (hC : IsPlace b C) : 2 ^ b * t ≤ C.size + t := by
  obtain ⟨C', hsz, hev⟩ := place2_restrict_circuit (PlaceMux.E b t)
    (fun p => PlaceMux.E_triv b t p) C
    (fun j : Fin t => pos (⟨0, Nat.two_pow_pos b⟩ : Fin (2 ^ b)) (Fin.natAdd b j))
    (fun j => PlaceMux.not_triv b t hb hC j)
  have hM : IsMux b C' := fun d a j => by
    rw [hev]; exact PlaceMux.out_E b t hC d a j
  have := mux_size_add_ge hM
  omega

/-- `(2^b - 1) * t ≤ size` for PLACE. -/
theorem place_ge_mux' {b t : ℕ} (hb : 1 ≤ b)
    (C : Circuit (fullSignature 2 Bool) (2 ^ b * (b + t) + 2 ^ b * b) (2 ^ b * (b + t)))
    (hC : IsPlace b C) : (2 ^ b - 1) * t ≤ C.size := by
  have := place_ge_mux hb C hC
  have h : (2 ^ b - 1) * t + t = 2 ^ b * t := by
    have := Nat.one_le_two_pow (n := b)
    rw [← Nat.succ_mul]; congr 1; omega
  omega

/-- Corollary for sorters of `2^b` keys of width `b + t`. -/
theorem sorter_ge_mux {b t : ℕ} (hb : 1 ≤ b)
    (C : Circuit (fullSignature 2 Bool) (2 ^ b * (b + t)) (2 ^ b * (b + t))) (hC : Sorts B2 C) :
    (2 ^ b - 1) * t ≤ C.size := by
  obtain ⟨h1, h2⟩ := sort_ge_place b C hC
  exact h2 ▸ place_ge_mux' hb _ h1

end SortVsCheck

