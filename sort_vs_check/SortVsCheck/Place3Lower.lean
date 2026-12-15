module

public import SortVsCheck.Place2
public import SortVsCheck.PlaceMux
public import SortVsCheck.Relative

/-!
# J5 (MOVE given the oracle): a linear lower bound for PLACE, any number of keys

`PLACE(n, w)` with `b`-bit rank advice, `2 ≤ n ≤ 2^b` (for three keys `b = 2`).

**Proved (unconditional).**  `placeN_lower_width`: every PLACE circuit has at least `3 * (w - 1)`
gates, for every `n ≥ 2` and every `w ≥ 1`.  In particular `PLACE(3, w) ≥ 3 w - 3`
(`place3_lower_width`), and `PLACE(n, w) ≥ 3 w - 3` for all `n ≥ 2`.

**Method.**  Keys `0, 1` are the swapped pair of `Place2.lean` (top bits `(s, ¬s)`, free low bits
`u_j, v_j`, advice ranks `(s, ¬s)` written in `b` bits); every other key `i ≥ 2` is the constant
all-ones word carrying the constant rank `i`.  The promise holds for every assignment of the
variables, the circuit's outputs at ranks `0, 1` are the conditional swap functions
`swapA`, `swapB`, and `swap_family_bound` gives three classes per low bit position.

**Why the restriction cannot do more.**  A restriction by literals (constants and (negated)
variables) that keeps the promise can realise at most two ranks vectors: each rank is a pair of
bits that must never be `11`, so each rank is a constant or a two-valued function of one variable,
and distinctness for all assignments forces a single transposition (for `n = 3`; the XOR trick of
`PlaceMux.lean` needs `n = 2^b`).  So three classes per bit position of the swapped pair is the
limit of the literal-restriction + class-counting method; a full `S₃` argument needs gate
elimination relative to the promise domain (not available here).

**Open (named Props, not proved).**
* `Place3SliceOpen k`: every PLACE circuit for three `w`-bit keys has at least `k * (w - 2)` gates
  (data: `k = 8` is the marginal data-touching cost of one routing slice with the controls
  given for free, `data/external/place/place3.md`).
* `place3_lower_of_slice`: conditional `PLACE(3, w) ≥ 8 (w - 2)`, hence `Place3LowerOpen
  (fun w => 8 * (w - 2))`-shaped.
-/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-! ## A general output lemma -/

/-- On an input whose ranks are the permutation `π` and whose keys respect it, a PLACE circuit
outputs key `π⁻¹ r` at position `r`. -/
theorem place_out_of_perm {n w b : ℕ} {C : Circuit (fullSignature 2 Bool) (n * w + n * b) (n * w)}
    (hC : IsPlace b C) {x : Fin (n * w + n * b) → Bool} (π : Equiv.Perm (Fin n))
    (hπ : ∀ i, placeRank x i = (π i).val)
    (hord : ∀ i j, π i < π j → val (key (placeKeys x) i) ≤ val (key (placeKeys x) j)) (r : Fin n) :
    key (C.eval B2 x) r = key (placeKeys x) (π.symm r) := by
  have hpromise : PlacePromise x := by
    refine ⟨fun i => ?_, fun i j he => ?_, fun i j hlt => ?_⟩
    · rw [hπ]; exact (π i).isLt
    · rw [hπ, hπ] at he
      exact π.injective (Fin.ext he)
    · rw [hπ, hπ] at hlt
      exact hord i j (Fin.lt_def.2 hlt)
  let y := ofKeys (fun r => key (placeKeys x) (π.symm r))
  have hy (r : Fin n) : key y r = key (placeKeys x) (π.symm r) := by
    funext j; simp [y, key]
  have hsorted : SortedKeys y := by
    intro i j hij
    rw [hy, hy]
    rcases lt_or_eq_of_le hij with h | h
    · apply hord
      simpa using h
    · rw [h]
  obtain ⟨hout, hs⟩ := hC x hpromise
  have heval : C.eval B2 x = y :=
    sorted_rearrangement_unique hs hsorted hout ⟨π.symm, hy⟩
  rw [heval, hy]

/-! ## Binary advice bits for the ranks `0` and `1` -/

/-- The `b`-bit word whose only possibly non-zero bit is the last one, equal to `c`. -/
def lastBit (b : ℕ) (c : Bool) : Fin b → Bool := fun l => decide ((l : ℕ) + 1 = b) && c

theorem val_lastBit : ∀ (b : ℕ) (c : Bool), 1 ≤ b → val (lastBit b c) = c.toNat
  | 0, _, h => by omega
  | b + 1, c, _ => by
    have e : (fun j : Fin b => lastBit (b + 1) c j.castSucc) = fun _ => false := by
      funext j
      have := j.isLt
      simp [lastBit]
      omega
    have e2 : val (lastBit (b + 1) c) =
        2 * val (fun j : Fin b => lastBit (b + 1) c j.castSucc) +
          (lastBit (b + 1) c (Fin.last b)).toNat := rfl
    rw [e2, e, val_const_false]
    simp [lastBit]

/-! ## The restriction -/

section restr
variable (n b k : ℕ)

/-- Bit `l` of key `i`: keys `0, 1` are `(s, u)`, `(¬s, v)`; every other key is all ones. -/
def pKey (y : Fin (1 + 2 * k) → Bool) (i : Fin n) : Fin (k + 1) → Bool := fun l =>
  if (i : ℕ) = 0 then Fin.cases (y (p2S k)) (fun l' => y (p2U l')) l
  else if (i : ℕ) = 1 then Fin.cases (!y (p2S k)) (fun l' => y (p2V l')) l
  else true

/-- Advice of key `i`: ranks `s`, `¬s`, and the constant `i`. -/
def pAdv (y : Fin (1 + 2 * k) → Bool) (i : Fin n) : Fin b → Bool :=
  if (i : ℕ) = 0 then lastBit b (y (p2S k))
  else if (i : ℕ) = 1 then lastBit b (!y (p2S k))
  else binTag b i

/-- The substituted PLACE input. -/
def pE (y : Fin (1 + 2 * k) → Bool) : Fin (n * (k + 1) + n * b) → Bool :=
  Fin.append (ofKeys (pKey n k y)) (ofKeys (pAdv n b k y))

variable {n b k}

theorem pE_keys (y : Fin (1 + 2 * k) → Bool) :
    placeKeys (pE n b k y) = ofKeys (pKey n k y) := by
  funext p; simp [placeKeys, pE, Fin.append_left]

theorem pE_adv (y : Fin (1 + 2 * k) → Bool) :
    placeAdvice (pE n b k y) = ofKeys (pAdv n b k y) := by
  funext p; simp [placeAdvice, pE, Fin.append_right]

theorem pE_triv (p : Fin (n * (k + 1) + n * b)) :
    Triv (fun y : Fin (1 + 2 * k) → Bool => pE n b k y p) := by
  induction p using Fin.addCases with
  | left p =>
    obtain ⟨i, l, rfl⟩ := pos_surjective p
    simp only [pE, Fin.append_left, ofKeys_pos, pKey]
    by_cases h0 : (i : ℕ) = 0
    · simp only [h0, ite_true]
      refine Fin.cases ?_ (fun l' => ?_) l
      · simp only [Fin.cases_zero]; exact atom_triv (Or.inr ⟨_, rfl⟩)
      · simp only [Fin.cases_succ]; exact atom_triv (Or.inr ⟨_, rfl⟩)
    · by_cases h1 : (i : ℕ) = 1
      · simp only [h0, h1, ite_true, ite_false]
        refine Fin.cases ?_ (fun l' => ?_) l
        · simp only [Fin.cases_zero]; exact Or.inr ⟨p2S k, true, by funext y; simp⟩
        · simp only [Fin.cases_succ]; exact atom_triv (Or.inr ⟨_, rfl⟩)
      · simp only [h0, h1, ite_false]; exact Or.inl ⟨true, rfl⟩
  | right p =>
    obtain ⟨i, l, rfl⟩ := pos_surjective p
    simp only [pE, Fin.append_right, ofKeys_pos, pAdv]
    by_cases h0 : (i : ℕ) = 0
    · simp only [h0, ite_true, lastBit]
      by_cases hl : (l : ℕ) + 1 = b
      · simp only [hl, decide_true, Bool.true_and]; exact atom_triv (Or.inr ⟨_, rfl⟩)
      · simp only [hl, decide_false, Bool.false_and]; exact Or.inl ⟨false, rfl⟩
    · by_cases h1 : (i : ℕ) = 1
      · simp only [h0, h1, ite_true, ite_false, lastBit, one_ne_zero]
        by_cases hl : (l : ℕ) + 1 = b
        · simp only [hl, decide_true, Bool.true_and]
          exact Or.inr ⟨p2S k, true, by funext y; simp⟩
        · simp only [hl, decide_false, Bool.false_and]; exact Or.inl ⟨false, rfl⟩
      · simp only [h0, h1, ite_false, binTag]; exact Or.inl ⟨_, rfl⟩

/-- The permutation: swap ranks `0` and `1` iff `s`. -/
def pPerm (hn : 2 ≤ n) (s : Bool) : Equiv.Perm (Fin n) :=
  if s then Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ else 1

theorem pPerm_val (hn : 2 ≤ n) (s : Bool) (i : Fin n) :
    ((pPerm hn s i : Fin n) : ℕ) =
      if (i : ℕ) = 0 then s.toNat else if (i : ℕ) = 1 then (!s).toNat else (i : ℕ) := by
  cases s
  · simp [pPerm]
    split_ifs <;> omega
  · simp only [pPerm, ite_true, Equiv.swap_apply_def]
    by_cases h0 : (i : ℕ) = 0
    · have : i = ⟨0, by omega⟩ := Fin.ext h0
      simp [this]
    · by_cases h1 : (i : ℕ) = 1
      · have : i = ⟨1, by omega⟩ := Fin.ext h1
        simp [this]
      · have a : i ≠ ⟨0, by omega⟩ := fun h => h0 (by rw [h])
        have c : i ≠ ⟨1, by omega⟩ := fun h => h1 (by rw [h])
        simp [a, c, h0, h1]

theorem pPerm_symm (hn : 2 ≤ n) (s : Bool) : (pPerm hn s).symm = pPerm hn s := by
  cases s
  · simp only [pPerm, Bool.false_eq_true, ite_false]; ext x; rfl
  · simp [pPerm, Equiv.symm_swap]

theorem pE_rank (hn : 2 ≤ n) (hb : 1 ≤ b) (hnb : n ≤ 2 ^ b) (y : Fin (1 + 2 * k) → Bool) (i : Fin n) :
    placeRank (pE n b k y) i = (pPerm hn (y (p2S k)) i : Fin n).val := by
  unfold placeRank
  have e : key (placeAdvice (pE n b k y)) i = pAdv n b k y i := by
    rw [pE_adv, key_ofKeys]
  rw [e, pPerm_val]
  by_cases h0 : (i : ℕ) = 0
  · simp only [pAdv, h0, ite_true]; exact val_lastBit b _ hb
  · by_cases h1 : (i : ℕ) = 1
    · simp only [pAdv, h0, h1, ite_true, ite_false]; exact val_lastBit b _ hb
    · simp only [pAdv, h0, h1, ite_false]
      rw [val_binTag]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hnb)

theorem val_pKey_other (y : Fin (1 + 2 * k) → Bool) (i : Fin n) (h0 : (i : ℕ) ≠ 0)
    (h1 : (i : ℕ) ≠ 1) : val (pKey n k y i) + 1 = 2 ^ (k + 1) := by
  have : pKey n k y i = fun _ => true := by
    funext l; simp [pKey, h0, h1]
  rw [this]; exact val_const_true _

theorem val_pKey_zero (y : Fin (1 + 2 * k) → Bool) (i : Fin n) (h0 : (i : ℕ) = 0) :
    ∃ a, a < 2 ^ k ∧ val (pKey n k y i) = (y (p2S k)).toNat * 2 ^ k + a := by
  have hv := val_cons (pKey n k y i)
  refine ⟨_, val_lt (fun j : Fin k => pKey n k y i j.succ), ?_⟩
  rw [hv]
  simp [pKey, h0]

theorem val_pKey_one (y : Fin (1 + 2 * k) → Bool) (i : Fin n) (h0 : (i : ℕ) = 1) :
    ∃ a, a < 2 ^ k ∧ val (pKey n k y i) = (!y (p2S k)).toNat * 2 ^ k + a := by
  have hv := val_cons (pKey n k y i)
  refine ⟨_, val_lt (fun j : Fin k => pKey n k y i j.succ), ?_⟩
  rw [hv]
  simp [pKey, h0]

theorem pE_ord (hn : 2 ≤ n) (y : Fin (1 + 2 * k) → Bool) (i j : Fin n)
    (h : pPerm hn (y (p2S k)) i < pPerm hn (y (p2S k)) j) :
    val (key (placeKeys (pE n b k y)) i) ≤ val (key (placeKeys (pE n b k y)) j) := by
  rw [pE_keys, key_ofKeys, key_ofKeys]
  have hlt := Fin.lt_def.1 h
  rw [pPerm_val, pPerm_val] at hlt
  have hi := val_lt (pKey n k y i)
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  by_cases hj0 : (j : ℕ) = 0
  · by_cases hi0 : (i : ℕ) = 0
    · simp [hi0, hj0] at hlt
    · by_cases hi1 : (i : ℕ) = 1
      · obtain ⟨a, ha, ea⟩ := val_pKey_zero y j hj0
        obtain ⟨c, hc, ec⟩ := val_pKey_one y i hi1
        rw [ea, ec]
        simp only [hi1, hj0, hi0, ite_true, ite_false, one_ne_zero] at hlt
        cases hs : y (p2S k) <;> simp [hs] at hlt ⊢ <;> omega
      · simp only [hi0, hi1, hj0, ite_true, ite_false] at hlt
        cases hs : y (p2S k) <;> simp [hs] at hlt <;> omega
  · by_cases hj1 : (j : ℕ) = 1
    · by_cases hi0 : (i : ℕ) = 0
      · obtain ⟨a, ha, ea⟩ := val_pKey_zero y i hi0
        obtain ⟨c, hc, ec⟩ := val_pKey_one y j hj1
        rw [ea, ec]
        simp only [hi0, hj1, hj0, ite_true, ite_false] at hlt
        cases hs : y (p2S k) <;> simp [hs] at hlt ⊢ <;> omega
      · by_cases hi1 : (i : ℕ) = 1
        · simp [hi1, hj1] at hlt
        · simp only [hi0, hi1, hj0, hj1, ite_true, ite_false] at hlt
          cases hs : y (p2S k) <;> simp [hs] at hlt <;> omega
    · have := val_pKey_other y j hj0 hj1
      omega

section outs
variable {n b k : ℕ}

theorem pE_outA (hn : 2 ≤ n) (hb : 1 ≤ b) (hnb : n ≤ 2 ^ b)
    {C : Circuit (fullSignature 2 Bool) (n * (k + 1) + n * b) (n * (k + 1))} (hC : IsPlace b C)
    (y : Fin (1 + 2 * k) → Bool) (j : Fin k) :
    C.eval B2 (pE n b k y) (pos (⟨0, by omega⟩ : Fin n) j.succ) = swapA (p2S k) p2U p2V j y := by
  have h := place_out_of_perm hC (pPerm hn (y (p2S k))) (pE_rank hn hb hnb y) (pE_ord hn y)
    ⟨0, by omega⟩
  have h2 := congrFun h j.succ
  rw [pE_keys, key_ofKeys] at h2
  change C.eval B2 (pE n b k y) (pos _ j.succ) = _ at h2
  rw [h2, pPerm_symm]
  cases hs : y (p2S k)
  · simp [pPerm_val, pKey, swapA, hs, p2U, p2V]
  · simp [pPerm_val, pKey, swapA, hs, p2U, p2V]

theorem pE_outB (hn : 2 ≤ n) (hb : 1 ≤ b) (hnb : n ≤ 2 ^ b)
    {C : Circuit (fullSignature 2 Bool) (n * (k + 1) + n * b) (n * (k + 1))} (hC : IsPlace b C)
    (y : Fin (1 + 2 * k) → Bool) (j : Fin k) :
    C.eval B2 (pE n b k y) (pos (⟨1, by omega⟩ : Fin n) j.succ) = swapB (p2S k) p2U p2V j y := by
  have h := place_out_of_perm hC (pPerm hn (y (p2S k))) (pE_rank hn hb hnb y) (pE_ord hn y)
    ⟨1, by omega⟩
  have h2 := congrFun h j.succ
  rw [pE_keys, key_ofKeys] at h2
  change C.eval B2 (pE n b k y) (pos _ j.succ) = _ at h2
  rw [h2, pPerm_symm]
  cases hs : y (p2S k)
  · simp [pPerm_val, pKey, swapB, hs, p2U, p2V]
  · simp [pPerm_val, pKey, swapB, hs, p2U, p2V]

/-- Output positions of the swapped bits. -/
def pSel (hn : 2 ≤ n) (k : ℕ) : Fin (k + k) → Fin (n * (k + 1)) :=
  Fin.addCases (fun j => pos (⟨0, by omega⟩ : Fin n) j.succ)
    (fun j => pos (⟨1, by omega⟩ : Fin n) j.succ)

/-- **PLACE for `n ≥ 2` keys of width `k + 1` needs `3 k` gates.** -/
theorem placeN_lower (hn : 2 ≤ n) (hb : 1 ≤ b) (hnb : n ≤ 2 ^ b)
    (C : Circuit (fullSignature 2 Bool) (n * (k + 1) + n * b) (n * (k + 1)))
    (hC : IsPlace b C) : 3 * k ≤ C.size := by
  have hA : ∀ j : Fin k, (fun y => C.eval B2 (pE n b k y) (pSel hn k (Fin.castAdd k j))) =
      swapA (p2S k) p2U p2V j := by
    intro j; funext y; simp only [pSel, Fin.addCases_left]; exact pE_outA hn hb hnb hC y j
  have hB : ∀ j : Fin k, (fun y => C.eval B2 (pE n b k y) (pSel hn k (Fin.natAdd k j))) =
      swapB (p2S k) p2U p2V j := by
    intro j; funext y; simp only [pSel, Fin.addCases_right]; exact pE_outB hn hb hnb hC y j
  have hnt : ∀ q, ¬Triv (fun y => C.eval B2 (pE n b k y) (pSel hn k q)) := by
    intro q
    refine Fin.addCases (fun j => ?_) (fun j => ?_) q
    · rw [hA]; exact swapA_not_triv (p2_swapVars k) j
    · rw [hB]; exact swapB_not_triv (p2_swapVars k) j
  obtain ⟨C', hsz, hev⟩ := place2_restrict_circuit (pE n b k) (fun p => pE_triv p) C (pSel hn k) hnt
  have hb3 := swap_family_bound (p2_swapVars k) Finset.univ (gateSet C'.program B2)
    (sl_gateSet C'.program B2 (fanInAtMost_two_full C'.program))
    (fun j _ => ⟨by
        have h := isWire_wireFunction C'.program B2 (C'.outputs (Fin.castAdd k j))
        have e : (fun y => C'.eval B2 y (Fin.castAdd k j)) = swapA (p2S k) p2U p2V j := by
          funext y; rw [hev, ← hA j]
        rw [← e]; exact h, by
        have h := isWire_wireFunction C'.program B2 (C'.outputs (Fin.natAdd k j))
        have e : (fun y => C'.eval B2 y (Fin.natAdd k j)) = swapB (p2S k) p2U p2V j := by
          funext y; rw [hev, ← hB j]
        rw [← e]; exact h⟩)
  have hc : (gateSet C'.program B2).card ≤ C'.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C'.size)))
      (f := fun j => C'.program.gateFunction B2 j))
  rw [Finset.card_univ, Fintype.card_fin] at hb3
  have := (N_le_card (gateSet C'.program B2))
  omega

/-- **`PLACE(n, w) ≥ 3 (w - 1)`** for every `n ≥ 2` (`2 ≤ n ≤ 2^b`, `b ≥ 1`) and every `w ≥ 1`. -/
theorem placeN_lower_width {w : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) (hnb : n ≤ 2 ^ b) (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (n * w + n * b) (n * w)) (hC : IsPlace b C) :
    3 * (w - 1) ≤ C.size := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  simpa using placeN_lower hn hb hnb C hC

/-- **Three keys.**  Every PLACE circuit for three `w`-bit keys with `2`-bit rank advice has at
least `3 w - 3` gates (`w ≥ 1`). -/
theorem place3_lower_width {w : ℕ} (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (3 * w + 3 * 2) (3 * w)) (hC : IsPlace 2 C) :
    3 * (w - 1) ≤ C.size :=
  placeN_lower_width (by norm_num) (by norm_num) (by norm_num) hw C hC

end outs
end restr

/-! ## Power-of-two key counts: combine with the MUX bound -/

/-- **Closed form for `n = 2^b` keys** (`b ≥ 1`, `w = b + t`): both `3 (w - 1)` (swapped pair) and
`(2^b - 1) * (w - b)` (MUX) hold. -/
theorem placePow_lower {b t : ℕ} (hb : 1 ≤ b)
    (C : Circuit (fullSignature 2 Bool) (2 ^ b * (b + t) + 2 ^ b * b) (2 ^ b * (b + t)))
    (hC : IsPlace b C) :
    max (3 * (b + t - 1)) ((2 ^ b - 1) * t) ≤ C.size := by
  refine max_le ?_ (place_ge_mux' hb C hC)
  have h2 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  exact placeN_lower_width h2 hb le_rfl (by omega) C hC

/-! ## OPEN: the per-slice bound that would give `8 (w - 2)` -/

/-- **OPEN (J5, `n = 3`, per-slice).**  Every PLACE circuit for three `w`-bit keys has at least
`k * (w - 2)` gates.  For `k = 8` this is the data value of the marginal cost of one routing slice
with the control functions supplied free (`data/external/place/place3.md`: UNSAT at 7, so `≥ 8`);
`Place3SliceOpen k` is exactly `Place3LowerOpen (fun w => k * (w - 2))` of `JobCosts.lean`. -/
def Place3SliceOpen (k : ℕ) : Prop :=
  ∀ w (C : Circuit (fullSignature 2 Bool) (3 * w + 3 * 2) (3 * w)), IsPlace 2 C →
    k * (w - 2) ≤ C.size

/-- **Conditional** on the data value of the slice cost, `PLACE(3, w) ≥ 8 (w - 2)`, combined with
the proved `3 (w - 1)`. -/
theorem place3_lower_of_slice (h : Place3SliceOpen 8) {w : ℕ} (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (3 * w + 3 * 2) (3 * w)) (hC : IsPlace 2 C) :
    max (3 * (w - 1)) (8 * (w - 2)) ≤ C.size :=
  max_le (place3_lower_width hw C hC) (h w C hC)

end SortVsCheck

#print axioms SortVsCheck.placeN_lower_width
#print axioms SortVsCheck.place3_lower_width
#print axioms SortVsCheck.placePow_lower
#print axioms SortVsCheck.place3_lower_of_slice
