module

public import SortVsCheck.KeyZero
public import SortVsCheck.Nand.BitKill

/-!
# The rank identity for sorters (exact, per bit)

`n + 1` keys of `w` bits, `F` a sorter, the last key `L` has its top `j` bits equal to `0`.
Let `z0` be `z` with bit `j` of `L` set to `false` and `m z` the number of other keys whose top
`j + 1` bits are all `0`.  Then for every output rank `r`

`F z (pos r j) = F z0 (pos r j) || (z (pos L j) && decide (m z = r))`.

Corollaries: `rank_bit_zero_of_le` (`F z0 (pos r j) = false` for `r ≤ m z`) and
`rank_bit_eq_of_ne` (`F z (pos r j) = F z0 (pos r j)` for `r ≠ m z`).
-/

@[expose] public section

namespace SortVsCheck.Nand
open SortVsCheck

open scoped Classical

/-- `z` with bit `j` of the last key cleared. -/
noncomputable def clearBit (n w : ℕ) (j : Fin w) (z : Fin ((n + 1) * w) → Bool) : Fin ((n + 1) * w) → Bool :=
  Function.update z (pos (Fin.last n) j) false

/-- Number of keys other than the last whose top `j + 1` bits are all `0`. -/
noncomputable def prefZeroCount (n w j : ℕ) (z : Fin ((n + 1) * w) → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin (n + 1) => t ≠ Fin.last n ∧ Zp j (key z t)).card

theorem val_split : ∀ {w : ℕ} (b : Fin w → Bool) (j : Fin w),
    val b = val (Function.update b j false) + (b j).toNat * 2 ^ (w - 1 - j)
  | 0, _, j => j.elim0
  | w + 1, b, j => by
    induction j using Fin.lastCases with
    | last =>
      simp only [val, Fin.val_last]
      have : (fun k : Fin w => Function.update b (Fin.last w) false k.castSucc) =
          fun k : Fin w => b k.castSucc := by
        funext k; exact Function.update_of_ne (Fin.castSucc_lt_last k).ne _ _
      rw [this]; simp
    | cast j' =>
      have ih := val_split (fun k : Fin w => b k.castSucc) j'
      simp only [val]
      have e1 : (Function.update b j'.castSucc false) (Fin.last w) = b (Fin.last w) :=
        Function.update_of_ne (Fin.castSucc_lt_last j').ne' _ _
      have e2 : (fun k : Fin w => Function.update b j'.castSucc false k.castSucc) =
          Function.update (fun k : Fin w => b k.castSucc) j' false := by
        funext k
        by_cases h : k = j'
        · subst h; simp
        · rw [Function.update_of_ne (fun e => h (Fin.castSucc_injective _ e)),
            Function.update_of_ne h]
      rw [e1, e2]
      have e3 : w + 1 - 1 - (j'.castSucc : ℕ) = (w - 1 - j') + 1 := by
        simp only [Fin.val_castSucc]; have := j'.isLt; omega
      rw [e3, pow_succ]
      simp only [Fin.val_castSucc] at *
      nlinarith [ih]

/-- If `val b < 2 ^ (w - j)` (the top `j` bits vanish) then bit `j` is `0` iff `val b < 2^(w-1-j)`. -/
theorem bit_false_iff {w : ℕ} (b : Fin w → Bool) {j : ℕ} (hj : j < w)
    (hb : val b < 2 ^ (w - j)) : b ⟨j, hj⟩ = false ↔ val b < 2 ^ (w - 1 - j) := by
  constructor
  · intro h
    have hz : Zp j b := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · intro k hk
        have : k = ⟨0, hj⟩ := Fin.ext (by simp at hk ⊢; omega)
        subst this; exact h
      · have h1 := (zp_iff (j - 1) b (by omega)).2 (by
          have : w - 1 - (j - 1) = w - j := by omega
          rw [this]; exact hb)
        intro k hk
        by_cases hkj : (k : ℕ) = j
        · have : k = ⟨j, hj⟩ := Fin.ext hkj
          subst this; exact h
        · exact h1 k (by omega)
    exact (zp_iff j b hj).1 hz
  · intro h
    by_contra hne
    have ht : b ⟨j, hj⟩ = true := by simpa using hne
    have := val_split b ⟨j, hj⟩
    simp only [ht, Bool.toNat_true, one_mul] at this
    have h0 : 0 ≤ val (Function.update b ⟨j, hj⟩ false) := Nat.zero_le _
    have hlt := (hb)
    omega

theorem key_clearBit_ne {n w : ℕ} (j : Fin w) (z : Fin ((n + 1) * w) → Bool) {t : Fin (n + 1)}
    (ht : t ≠ Fin.last n) : key (clearBit n w j z) t = key z t := by
  funext l
  simp only [key, clearBit]
  exact Function.update_of_ne (fun e => ht (pos_injective e).1) _ _

theorem key_clearBit_last {n w : ℕ} (j : Fin w) (z : Fin ((n + 1) * w) → Bool) :
    key (clearBit n w j z) (Fin.last n) = Function.update (key z (Fin.last n)) j false := by
  funext l
  simp only [key, clearBit]
  by_cases h : l = j
  · subst h; simp
  · rw [Function.update_of_ne h]
    exact Function.update_of_ne (fun e => h (pos_injective e).2) _ _

/-- Value counts: number of keys below `c`. -/
noncomputable def cnt {n w : ℕ} (z : Fin (n * w) → Bool) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin n => val (key z t) < c).card

theorem cnt_mono {n w : ℕ} (z : Fin (n * w) → Bool) {c c' : ℕ} (h : c ≤ c') : cnt z c ≤ cnt z c' :=
  Finset.card_le_card fun t ht => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega

section main

variable {n w : ℕ} {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool}

theorem rank_bit_true (hF : IsSort F) {j : ℕ} (hj : j < w)
    (z : Fin ((n + 1) * w) → Bool)
    (hz : ∀ l : Fin w, (l : ℕ) < j → z (pos (Fin.last n) l) = false)
    (hx : z (pos (Fin.last n) ⟨j, hj⟩) = true) (r : Fin (n + 1)) :
    F z (pos r ⟨j, hj⟩) = (F (clearBit n w ⟨j, hj⟩ z) (pos r ⟨j, hj⟩) ||
      decide (prefZeroCount n w j z = r)) := by
  set u := 2 ^ (w - 1 - j) with hu
  set jf : Fin w := ⟨j, hj⟩ with hjf
  set z0 := clearBit n w jf z with hz0
  set L := Fin.last n with hL
  have hu2 : 2 ^ (w - j) = 2 * u := by
    rw [hu, ← pow_succ']; congr 1; omega
  -- values of the last key
  have hkL : key z0 L = Function.update (key z L) jf false := key_clearBit_last jf z
  have hsplit := val_split (key z L) jf
  have hbitL : key z L jf = true := hx
  simp only [hbitL, Bool.toNat_true, one_mul] at hsplit
  rw [← hkL] at hsplit
  have hZp0 : Zp j (key z0 L) := by
    intro k hk
    rw [hkL]
    by_cases h : k = jf
    · subst h; simp
    · rw [Function.update_of_ne h]
      exact hz k (by
        have : (k : ℕ) ≠ j := fun e => h (Fin.ext e)
        omega)
  have hv0 : val (key z0 L) < u := (zp_iff j _ hj).1 hZp0
  have hv1 : val (key z L) = val (key z0 L) + u := by rw [hsplit]
  -- counts
  have hm_u : cnt z u = prefZeroCount n w j z := by
    unfold cnt prefZeroCount
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ht : t = L
    · subst ht; simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_lt]; omega
    · have := zp_iff j (key z t) hj
      rw [this]
      exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩
  have hm0_u : cnt z0 u = prefZeroCount n w j z + 1 := by
    rw [← hm_u]
    unfold cnt
    have : (Finset.univ.filter fun t : Fin (n + 1) => val (key z0 t) < u) =
        insert L (Finset.univ.filter fun t : Fin (n + 1) => val (key z t) < u) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases ht : t = L
      · subst ht; simp [hv0]
      · rw [key_clearBit_ne jf z ht]; simp [ht]
    rw [this, Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    omega
  have hbig : ∀ c, 2 * u ≤ c → cnt z0 c = cnt z c := by
    intro c hc
    unfold cnt
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ht : t = L
    · subst ht; constructor <;> intro _ <;> omega
    · rw [key_clearBit_ne jf z ht]
  -- rank equations
  have hr : ∀ c, val (key (F z) r) < c ↔ (r : ℕ) < cnt z c := fun c => rank_lemma (hF z).1 (hF z).2 c r
  have hr0 : ∀ c, val (key (F z0) r) < c ↔ (r : ℕ) < cnt z0 c := fun c => rank_lemma (hF z0).1 (hF z0).2 c r
  have hk : ∀ y : Fin ((n + 1) * w) → Bool, key (F y) r jf = F y (pos r jf) := fun y => rfl
  have hmA : prefZeroCount n w j z + 1 ≤ cnt z (2 * u) := by
    rw [← hbig _ le_rfl, ← hm0_u]; exact cnt_mono z0 (by omega)
  by_cases hrA : (r : ℕ) < cnt z (2 * u)
  · have ho : val (key (F z) r) < 2 * u := (hr _).2 hrA
    have ho0 : val (key (F z0) r) < 2 * u := (hr0 _).2 (by rw [hbig _ le_rfl]; exact hrA)
    have b1 := bit_false_iff (key (F z) r) hj (by rw [hu2]; exact ho)
    have b0 := bit_false_iff (key (F z0) r) hj (by rw [hu2]; exact ho0)
    have e1 : F z (pos r jf) = false ↔ (r : ℕ) < prefZeroCount n w j z := by
      rw [← hm_u, ← hr u]; exact b1
    have e0 : F z0 (pos r jf) = false ↔ (r : ℕ) < prefZeroCount n w j z + 1 := by
      rw [← hm0_u, ← hr0 u]; exact b0
    cases hb : F z (pos r jf) <;> cases hb0 : F z0 (pos r jf) <;>
      simp [hb, hb0] at e1 e0 ⊢ <;> omega
  · have ho : ¬ val (key (F z) r) < 2 * u := fun h => hrA ((hr _).1 h)
    have ho0 : ¬ val (key (F z0) r) < 2 * u := fun h =>
      hrA (by rw [← hbig _ le_rfl]; exact (hr0 _).1 h)
    have heq : val (key (F z) r) = val (key (F z0) r) := by
      have h1 : val (key (F z) r) < val (key (F z) r) + 1 := Nat.lt_succ_self _
      have h2 : val (key (F z0) r) < val (key (F z0) r) + 1 := Nat.lt_succ_self _
      have a1 := (hr0 (val (key (F z) r) + 1)).2 (by
        rw [hbig _ (by omega)]; exact (hr _).1 h1)
      have a2 := (hr (val (key (F z0) r) + 1)).2 (by
        rw [← hbig _ (by omega)]; exact (hr0 _).1 h2)
      omega
    have := congrFun (val_injective heq) jf
    have hlt : ¬ (prefZeroCount n w j z = (r : ℕ)) := by omega
    simp only [hk] at this
    simp [this, hlt]

theorem cnt_clear_u {j : ℕ} (hj : j < w) (z : Fin ((n + 1) * w) → Bool)
    (hz : ∀ l : Fin w, (l : ℕ) < j → z (pos (Fin.last n) l) = false) :
    cnt (clearBit n w ⟨j, hj⟩ z) (2 ^ (w - 1 - j)) = prefZeroCount n w j z + 1 := by
  set u := 2 ^ (w - 1 - j) with hu
  set jf : Fin w := ⟨j, hj⟩ with hjf
  set z0 := clearBit n w jf z with hz0
  have hkL : key z0 (Fin.last n) = Function.update (key z (Fin.last n)) jf false :=
    key_clearBit_last jf z
  have hZp0 : Zp j (key z0 (Fin.last n)) := by
    intro k hk
    rw [hkL]
    by_cases h : k = jf
    · subst h; simp
    · rw [Function.update_of_ne h]
      exact hz k (by
        have : (k : ℕ) ≠ j := fun e => h (Fin.ext e)
        omega)
  have hv0 : val (key z0 (Fin.last n)) < u := (zp_iff j _ hj).1 hZp0
  unfold cnt prefZeroCount
  have : (Finset.univ.filter fun t : Fin (n + 1) => val (key z0 t) < u) =
      insert (Fin.last n) (Finset.univ.filter fun t : Fin (n + 1) =>
        t ≠ Fin.last n ∧ Zp j (key z t)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases ht : t = Fin.last n
    · subst ht; simp [hv0]
    · rw [key_clearBit_ne jf z ht, zp_iff j _ hj]; simp [ht, hu]
  rw [this, Finset.card_insert_of_notMem]
  simp

/-- **Rank identity.** -/
theorem rank_bit_identity (hF : IsSort F) {j : ℕ} (hj : j < w)
    (z : Fin ((n + 1) * w) → Bool)
    (hz : ∀ l : Fin w, (l : ℕ) < j → z (pos (Fin.last n) l) = false) (r : Fin (n + 1)) :
    F z (pos r ⟨j, hj⟩) = (F (clearBit n w ⟨j, hj⟩ z) (pos r ⟨j, hj⟩) ||
      (z (pos (Fin.last n) ⟨j, hj⟩) && decide (prefZeroCount n w j z = r))) := by
  cases hx : z (pos (Fin.last n) ⟨j, hj⟩)
  · have : clearBit n w ⟨j, hj⟩ z = z := by
      unfold clearBit
      exact Function.update_eq_self_iff.2 hx.symm
    rw [this]; simp
  · have := rank_bit_true hF hj z hz hx r
    simpa using this

/-- All-zero prefixes occupy ranks `0 .. m`. -/
theorem rank_bit_zero_of_le (hF : IsSort F) {j : ℕ} (hj : j < w)
    (z : Fin ((n + 1) * w) → Bool)
    (hz : ∀ l : Fin w, (l : ℕ) < j → z (pos (Fin.last n) l) = false) (r : Fin (n + 1))
    (hr : (r : ℕ) ≤ prefZeroCount n w j z) :
    F (clearBit n w ⟨j, hj⟩ z) (pos r ⟨j, hj⟩) = false := by
  set z0 := clearBit n w ⟨j, hj⟩ z with hz0
  have h1 : val (key (F z0) r) < 2 ^ (w - 1 - j) := by
    have := (rank_lemma (hF z0).1 (hF z0).2 (2 ^ (w - 1 - j)) r).2
    apply this
    have e : (Finset.univ.filter fun t : Fin (n + 1) => val (key z0 t) < 2 ^ (w - 1 - j)).card
      = prefZeroCount n w j z + 1 := cnt_clear_u hj z hz
    omega
  have hb : val (key (F z0) r) < 2 ^ (w - j) := by
    have : 2 ^ (w - 1 - j) ≤ 2 ^ (w - j) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact (bit_false_iff (key (F z0) r) hj hb).2 h1

/-- Away from rank `m` the bit does not depend on `x`. -/
theorem rank_bit_eq_of_ne (hF : IsSort F) {j : ℕ} (hj : j < w)
    (z : Fin ((n + 1) * w) → Bool)
    (hz : ∀ l : Fin w, (l : ℕ) < j → z (pos (Fin.last n) l) = false) (r : Fin (n + 1))
    (hr : (r : ℕ) ≠ prefZeroCount n w j z) :
    F z (pos r ⟨j, hj⟩) = F (clearBit n w ⟨j, hj⟩ z) (pos r ⟨j, hj⟩) := by
  rw [rank_bit_identity hF hj z hz r]
  have : ¬ (prefZeroCount n w j z = (r : ℕ)) := fun h => hr h.symm
  simp [this]

end main

end SortVsCheck.Nand
