module

public import SortVsCheck.Place2
public import SortVsCheck.PlaceMux
public import SortVsCheck.Relative

/-!
# J5 (MOVE given the oracle): a linear lower bound for PLACE, any number of keys

`PLACE(n, w)` with `b`-bit rank advice, `2 ≤ n ≤ 2^b` (for three keys `b = 2`).

**Proved (unconditional).**
* `placeN_lower_width`: every PLACE circuit has at least `3 * (w - 1)` gates, for every `n ≥ 2`
  and every `w ≥ 1`; `place3_lower_width` / `place3_lower_closed`: `PLACE(3, w) ≥ 3 (w - 1)`.
* `placeN_lower_pairs` (general `n`): `3 * ⌊n/2⌋ * (w - 1 - ⌈log₂ ⌊n/2⌋⌉) ≤ size` for
  `2 ≤ n ≤ 2^b`: `⌊n/2⌋` disjoint swapped pairs, three classes per pair per free bit position
  (`mswap_family_bound`, `placeMulti_lower`).  Per-position constant `k(n) = 3 ⌊n/2⌋`, key
  prefix cost `⌈log₂ ⌊n/2⌋⌉ + 1`.
* `placePow_lower`: for `n = 2^b` also `(2^b - 1) (w - b)` (MUX); the pair bound is larger.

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


/-! ## Several disjoint swapped pairs: the family bound -/

section multi_family
variable {m : ℕ} {ι : Type}

/-- Pairwise distinct control / data variables: for every index `a` a selector `S a` and two data
variables `U a`, `V a`; selectors may be shared, data variables are all distinct and distinct from
every selector. -/
structure MSwap (S U V : ι → Fin m) : Prop where
  sU : ∀ a b, U a ≠ S b
  sV : ∀ a b, V a ≠ S b
  UV : ∀ a b, U a ≠ V b
  UU : ∀ a b, U a = U b → a = b
  VV : ∀ a b, V a = V b → a = b

/-- `s ? v : u`. -/
def mA (S U V : ι → Fin m) (a : ι) : BF m := fun z => cond (z (S a)) (z (V a)) (z (U a))

/-- `s ? u : v`. -/
def mB (S U V : ι → Fin m) (a : ι) : BF m := fun z => cond (z (S a)) (z (U a)) (z (V a))

variable {S U V : ι → Fin m}

theorem MSwap.single (h : MSwap S U V) (a : ι) :
    SwapVars (S a) (fun _ : Fin 1 => U a) (fun _ => V a) where
  sU _ := h.sU a a
  sV _ := h.sV a a
  UV _ _ := h.UV a a
  UU _ _ _ := Subsingleton.elim _ _
  VV _ _ _ := Subsingleton.elim _ _

theorem precomp_other_mA (h : MSwap S U V) {a b : ι} (hab : a ≠ b) :
    precomp (upd (V b) false) (precomp (upd (U b) false) (mA S U V a)) = mA S U V a := by
  funext z
  have a1 := h.sU b a
  have a2 := h.sV b a
  have a3 : U b ≠ U a := fun e => hab (h.UU _ _ e).symm
  have a4 : V b ≠ V a := fun e => hab (h.VV _ _ e).symm
  have a5 := h.UV b a
  have a6 := h.UV a b
  simp [precomp, mA, upd, Function.update_apply, a1, a2, a3, a4, a5, a6, a1.symm, a2.symm,
    a3.symm, a4.symm, a5.symm, a6.symm]

theorem precomp_other_mB (h : MSwap S U V) {a b : ι} (hab : a ≠ b) :
    precomp (upd (V b) false) (precomp (upd (U b) false) (mB S U V a)) = mB S U V a := by
  funext z
  have a1 := h.sU b a
  have a2 := h.sV b a
  have a3 : U b ≠ U a := fun e => hab (h.UU _ _ e).symm
  have a4 : V b ≠ V a := fun e => hab (h.VV _ _ e).symm
  have a5 := h.UV b a
  have a6 := h.UV a b
  simp [precomp, mB, upd, Function.update_apply, a1, a2, a3, a4, a5, a6, a1.symm, a2.symm,
    a3.symm, a4.symm, a5.symm, a6.symm]

/-- **Three classes per swapped bit pair, over several pairs of keys.** -/
theorem mswap_family_bound [DecidableEq ι] (h : MSwap S U V) (J : Finset ι) :
    ∀ F : Finset (BF m), SL F →
      (∀ a ∈ J, IsWire F (mA S U V a) ∧ IsWire F (mB S U V a)) → 3 * J.card ≤ N F := by
  induction J using Finset.induction_on with
  | empty => intros; simp
  | insert a J ha ih =>
    intro F hF hW
    have haW := hW a (Finset.mem_insert_self _ _)
    have hs := h.single a
    have hAS : mA S U V a ∈ F :=
      haW.1.resolve_left fun x => swapA_not_triv hs 0 (atom_triv x)
    have step1 := stepB hF (U a) ⟨_, hAS, swapA_not_triv hs 0, swapA_dep hs 0⟩
    set F1 := F.image (precomp (upd (U a) false)) with hF1
    have hF1sl : SL F1 := sl_cmp _ (upd_atom (U a) false) hF
    have hsv : V a ≠ S a := h.sV a a
    have hA1 : IsWire F1 (swapA1 (S a) (V a)) := by
      have e : precomp (upd (U a) false) (mA S U V a) = swapA1 (S a) (V a) :=
        precomp_swapA hs 0
      rw [← e]; exact isWire_cmp _ (upd_atom _ _) haW.1
    have hB1 : IsWire F1 (swapB1 (S a) (V a)) := by
      have e : precomp (upd (U a) false) (mB S U V a) = swapB1 (S a) (V a) :=
        precomp_swapB hs 0
      rw [← e]; exact isWire_cmp _ (upd_atom _ _) haW.2
    have step2 := place2_kill_two (upd (V a) false) (upd_atom (V a) false) hA1 hB1
      (swapA1_not_triv hsv) (swapB1_not_triv hsv) (swapAB1_ne hsv) (swapA1_e2 _ _)
      (swapB1_e2 _ _)
    set F2 := F1.image (precomp (upd (V a) false)) with hF2
    have hF2sl : SL F2 := sl_cmp _ (upd_atom (V a) false) hF1sl
    have ih2 := ih F2 hF2sl (by
      intro i hi
      have hia : i ≠ a := fun e => ha (e ▸ hi)
      have hiW := hW i (Finset.mem_insert_of_mem hi)
      refine ⟨?_, ?_⟩
      · have := isWire_cmp _ (upd_atom (V a) false)
          (isWire_cmp _ (upd_atom (U a) false) hiW.1)
        rwa [precomp_other_mA h hia] at this
      · have := isWire_cmp _ (upd_atom (V a) false)
          (isWire_cmp _ (upd_atom (U a) false) hiW.2)
        rwa [precomp_other_mB h hia] at this)
    rw [Finset.card_insert_of_notMem ha]
    omega

end multi_family


/-! ## Several disjoint swapped pairs: the restriction -/

section multi
variable (n m t k b' : ℕ)

/-- Variable of the selector `s_p` of pair `p`. -/
def sv (p : Fin m) : Fin (m + (m * k + m * k)) := Fin.castAdd _ p

/-- Variable of the free low bit `j` of key `2p`. -/
def uv (p : Fin m) (j : Fin k) : Fin (m + (m * k + m * k)) :=
  Fin.natAdd m (Fin.castAdd (m * k) (pos p j))

/-- Variable of the free low bit `j` of key `2p + 1`. -/
def vv (p : Fin m) (j : Fin k) : Fin (m + (m * k + m * k)) :=
  Fin.natAdd m (Fin.natAdd (m * k) (pos p j))

theorem mswapVars : MSwap (ι := Fin m × Fin k) (fun a => sv m k a.1)
    (fun a => uv m k a.1 a.2) (fun a => vv m k a.1 a.2) where
  sU a b := by
    simp only [uv, sv, ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
    have := b.1.isLt; omega
  sV a b := by
    simp only [vv, sv, ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
    have := b.1.isLt; omega
  UV a b := by
    simp only [uv, vv, ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
    have := (pos a.1 a.2).isLt; omega
  UU a b h := by
    simp only [uv, Fin.natAdd_inj, Fin.castAdd_inj] at h
    have := pos_injective h
    exact Prod.ext this.1 this.2
  VV a b h := by
    simp only [vv, Fin.natAdd_inj] at h
    have := pos_injective h
    exact Prod.ext this.1 this.2

variable {n m t k b'}

/-- The selector governing key `i` (false outside the paired keys). -/
def sA (y : Fin (m + (m * k + m * k)) → Bool) (i : ℕ) : Bool :=
  if h : i < 2 * m then y (sv m k ⟨i / 2, by omega⟩) else false

/-- Last prefix bit of key `i`: parity xor selector. -/
def cb (y : Fin (m + (m * k + m * k)) → Bool) (i : ℕ) : Bool :=
  xor (decide (i % 2 = 1)) (sA y i)

/-- The rank of key `i` (the position the pair swap sends it to). -/
def rk (y : Fin (m + (m * k + m * k)) → Bool) (i : ℕ) : ℕ :=
  if i < 2 * m then 2 * (i / 2) + (cb y i).toNat else i

theorem cb_triv {i : ℕ} (h : i < 2 * m) : Triv (fun y : Fin (m + (m * k + m * k)) → Bool => cb y i) :=
  Or.inr ⟨sv m k ⟨i / 2, by omega⟩, decide (i % 2 = 1), by funext y; simp [cb, sA, h]⟩

/-- Key `i`: pair `p = i / 2` has prefix `p` (`t` bits), then `cb`, then the free low bits;
unpaired keys are all ones. -/
def pKeyN (n m t k : ℕ) (y : Fin (m + (m * k + m * k)) → Bool) (i : Fin n) : Fin (t + 1 + k) → Bool :=
  if h : (i : ℕ) < 2 * m then
    Fin.append (Fin.append (binTag t (i / 2)) (fun _ : Fin 1 => cb y i))
      (fun j : Fin k => if (i : ℕ) % 2 = 0 then y (uv m k ⟨i / 2, by omega⟩ j)
        else y (vv m k ⟨i / 2, by omega⟩ j))
  else fun _ => true

/-- Advice of key `i`: its rank. -/
def pAdvN (n m k b' : ℕ) (y : Fin (m + (m * k + m * k)) → Bool) (i : Fin n) : Fin (b' + 1) → Bool :=
  if (i : ℕ) < 2 * m then Fin.append (binTag b' (i / 2)) (fun _ : Fin 1 => cb y i)
  else binTag (b' + 1) i

/-- The substituted PLACE input. -/
def pEN (n m t k b' : ℕ) (y : Fin (m + (m * k + m * k)) → Bool) :
    Fin (n * (t + 1 + k) + n * (b' + 1)) → Bool :=
  Fin.append (ofKeys (pKeyN n m t k y)) (ofKeys (pAdvN n m k b' y))

theorem pEN_keys (y : Fin (m + (m * k + m * k)) → Bool) :
    placeKeys (pEN n m t k b' y) = ofKeys (pKeyN n m t k y) := by
  funext p; simp [placeKeys, pEN, Fin.append_left]

theorem pEN_adv (y : Fin (m + (m * k + m * k)) → Bool) :
    placeAdvice (pEN n m t k b' y) = ofKeys (pAdvN n m k b' y) := by
  funext p; simp [placeAdvice, pEN, Fin.append_right]

theorem pEN_triv (p : Fin (n * (t + 1 + k) + n * (b' + 1))) :
    Triv (fun y : Fin (m + (m * k + m * k)) → Bool => pEN n m t k b' y p) := by
  induction p using Fin.addCases with
  | left p =>
    obtain ⟨i, l, rfl⟩ := pos_surjective p
    simp only [pEN, Fin.append_left, ofKeys_pos, pKeyN]
    by_cases h : (i : ℕ) < 2 * m
    · simp only [h, dif_pos]
      induction l using Fin.addCases with
      | left l1 =>
        induction l1 using Fin.addCases with
        | left l0 => simp only [Fin.append_left]; exact Or.inl ⟨_, rfl⟩
        | right l0 => simp only [Fin.append_left, Fin.append_right]; exact cb_triv h
      | right j =>
        simp only [Fin.append_right]
        split_ifs
        · exact atom_triv (Or.inr ⟨_, rfl⟩)
        · exact atom_triv (Or.inr ⟨_, rfl⟩)
    · simp only [h, dif_neg, not_false_eq_true]; exact Or.inl ⟨true, rfl⟩
  | right p =>
    obtain ⟨i, l, rfl⟩ := pos_surjective p
    simp only [pEN, Fin.append_right, ofKeys_pos, pAdvN]
    by_cases h : (i : ℕ) < 2 * m
    · simp only [h, ite_true]
      induction l using Fin.addCases with
      | left l0 => simp only [Fin.append_left]; exact Or.inl ⟨_, rfl⟩
      | right l0 => simp only [Fin.append_right]; exact cb_triv h
    · simp only [h, ite_false]; exact Or.inl ⟨_, rfl⟩


theorem sA_lt {y : Fin (m + (m * k + m * k)) → Bool} {i : ℕ} (h : sA y i = true) : i < 2 * m := by
  by_contra hi
  simp [sA, hi] at h

theorem sA_pair (y : Fin (m + (m * k + m * k)) → Bool) {i j : ℕ} (hi : i < 2 * m) (hj : j < 2 * m)
    (h : i / 2 = j / 2) : sA y i = sA y j := by
  simp only [sA, hi, hj, dif_pos]
  congr 2
  exact Fin.ext h

/-- The rank map: swap `2p` and `2p+1` iff `s_p`. -/
def gN (y : Fin (m + (m * k + m * k)) → Bool) (i : Fin n) (hm : 2 * m ≤ n) : Fin n :=
  ⟨if sA y i then (if (i : ℕ) % 2 = 0 then i + 1 else i - 1) else i, by
    by_cases hs : sA y i = true
    · have := sA_lt hs
      simp only [hs, ite_true]
      split_ifs <;> omega
    · simp only [hs, ite_false, Bool.not_eq_true] ; exact i.isLt⟩

theorem gN_val_true (y : Fin (m + (m * k + m * k)) → Bool) (hm : 2 * m ≤ n) (i : Fin n)
    (hs : sA y i = true) :
    ((gN y i hm : Fin n) : ℕ) = if (i : ℕ) % 2 = 0 then (i : ℕ) + 1 else (i : ℕ) - 1 := by
  simp [gN, hs]

theorem gN_val_false (y : Fin (m + (m * k + m * k)) → Bool) (hm : 2 * m ≤ n) (i : Fin n)
    (hs : sA y i = false) : ((gN y i hm : Fin n) : ℕ) = i := by
  simp [gN, hs]

theorem gN_involutive (y : Fin (m + (m * k + m * k)) → Bool) (hm : 2 * m ≤ n) :
    Function.Involutive (fun i : Fin n => gN y i hm) := by
  intro i
  show gN y (gN y i hm) hm = i
  cases hs : sA y i
  · have e : gN y i hm = i := Fin.ext (gN_val_false y hm i hs)
    rw [e, e]
  · have hi := sA_lt hs
    have hg := gN_val_true y hm i hs
    have h1 : sA y ((gN y i hm : Fin n) : ℕ) = true := by
      rw [← hs]
      symm
      apply sA_pair y hi
      · split_ifs at hg <;> omega
      · split_ifs at hg <;> omega
    apply Fin.ext
    rw [gN_val_true y hm _ h1, hg]
    split_ifs <;> omega

/-- The permutation. -/
def pPermN (y : Fin (m + (m * k + m * k)) → Bool) (hm : 2 * m ≤ n) : Equiv.Perm (Fin n) :=
  (gN_involutive y hm).toPerm _

theorem pPermN_symm (y : Fin (m + (m * k + m * k)) → Bool) (hm : 2 * m ≤ n) :
    (pPermN y hm).symm = pPermN y hm := by
  ext i; rfl

theorem pPermN_val (y : Fin (m + (m * k + m * k)) → Bool) (hm : 2 * m ≤ n) (i : Fin n) :
    ((pPermN y hm i : Fin n) : ℕ) = rk y i := by
  show ((gN y i hm : Fin n) : ℕ) = rk y i
  by_cases h : (i : ℕ) < 2 * m
  · cases hs : sA y i
    · rw [gN_val_false y hm i hs]
      rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with hp | hp
      · have hp' : ¬ (i : ℕ) % 2 = 1 := by omega
        simp [rk, cb, h, hs, hp, hp']; omega
      · have hp' : ¬ (i : ℕ) % 2 = 0 := by omega
        simp [rk, cb, h, hs, hp, hp']; omega
    · rw [gN_val_true y hm i hs]
      rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with hp | hp
      · have hp' : ¬ (i : ℕ) % 2 = 1 := by omega
        simp [rk, cb, h, hs, hp, hp']; omega
      · have hp' : ¬ (i : ℕ) % 2 = 0 := by omega
        simp [rk, cb, h, hs, hp, hp']; omega
  · have : sA y i = false := by simp [sA, h]
    rw [gN_val_false y hm i this]
    simp [rk, h]

/-- Constants of the construction. -/
structure MP (n m t b' : ℕ) : Prop where
  hm : 2 * m ≤ n
  hmt : m ≤ 2 ^ t
  hnb : n ≤ 2 ^ (b' + 1)

theorem val_one_bit (c : Bool) : val (fun _ : Fin 1 => c) = c.toNat := by
  simp [val]

theorem pEN_rank (hP : MP n m t b') (y : Fin (m + (m * k + m * k)) → Bool) (i : Fin n) :
    placeRank (pEN n m t k b' y) i = rk y i := by
  unfold placeRank
  rw [pEN_adv, key_ofKeys]
  by_cases h : (i : ℕ) < 2 * m
  · simp only [pAdvN, h, ite_true, rk]
    rw [val_append, val_binTag, val_one_bit]
    have h1 : (i : ℕ) / 2 < 2 ^ b' := by
      have := hP.hnb
      rw [pow_succ] at this
      omega
    rw [Nat.mod_eq_of_lt h1]
    simp; omega
  · simp only [pAdvN, h, ite_false, rk]
    rw [val_binTag]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hP.hnb)

theorem val_pKeyN_pair (hP : MP n m t b') (y : Fin (m + (m * k + m * k)) → Bool) (i : Fin n)
    (h : (i : ℕ) < 2 * m) :
    ∃ a, a < 2 ^ k ∧ val (pKeyN n m t k y i) = rk y i * 2 ^ k + a := by
  have e : pKeyN n m t k y i =
      Fin.append (Fin.append (binTag t (i / 2)) (fun _ : Fin 1 => cb y i))
      (fun j : Fin k => if (i : ℕ) % 2 = 0 then y (uv m k ⟨i / 2, by omega⟩ j)
        else y (vv m k ⟨i / 2, by omega⟩ j)) := by
    simp only [pKeyN, h, dif_pos]
  refine ⟨val (fun j : Fin k => if (i : ℕ) % 2 = 0 then y (uv m k ⟨i / 2, by omega⟩ j)
        else y (vv m k ⟨i / 2, by omega⟩ j)), val_lt _, ?_⟩
  rw [e, val_append, val_append, val_binTag, val_one_bit]
  have h1 : (i : ℕ) / 2 < 2 ^ t := lt_of_lt_of_le (by omega) hP.hmt
  rw [Nat.mod_eq_of_lt h1]
  simp only [rk, h, ite_true]
  ring_nf

theorem val_pKeyN_other (y : Fin (m + (m * k + m * k)) → Bool) (i : Fin n)
    (h : ¬(i : ℕ) < 2 * m) : val (pKeyN n m t k y i) + 1 = 2 ^ (t + 1 + k) := by
  have : pKeyN n m t k y i = fun _ => true := by simp [pKeyN, h]
  rw [this]; exact val_const_true _

theorem rk_lt (y : Fin (m + (m * k + m * k)) → Bool) {i : ℕ} (h : i < 2 * m) : rk y i < 2 * m := by
  simp only [rk, h, ite_true]
  have := Bool.toNat_le (cb y i)
  omega

theorem pEN_ord (hP : MP n m t b') (y : Fin (m + (m * k + m * k)) → Bool) (i j : Fin n)
    (h : pPermN y hP.hm i < pPermN y hP.hm j) :
    val (key (placeKeys (pEN n m t k b' y)) i) ≤ val (key (placeKeys (pEN n m t k b' y)) j) := by
  rw [pEN_keys, key_ofKeys, key_ofKeys]
  have hlt := Fin.lt_def.1 h
  rw [pPermN_val, pPermN_val] at hlt
  by_cases hj : (j : ℕ) < 2 * m
  · have hi : (i : ℕ) < 2 * m := by
      by_contra hi
      have h3 := rk_lt y hj
      have h4 : rk y i = i := by simp [rk, hi]
      omega
    obtain ⟨a, ha, ea⟩ := val_pKeyN_pair hP y i hi
    obtain ⟨c, hc, ec⟩ := val_pKeyN_pair hP y j hj
    rw [ea, ec]
    have : (rk y i + 1) * 2 ^ k ≤ rk y j * 2 ^ k := Nat.mul_le_mul_right _ hlt
    nlinarith
  · have h1 := val_pKeyN_other (t := t) y j hj
    have h2 := val_lt (pKeyN n m t k y i)
    omega


theorem pKeyN_low (y : Fin (m + (m * k + m * k)) → Bool) {i : Fin n} (hi : (i : ℕ) < 2 * m)
    (p : Fin m) (hp : (i : ℕ) / 2 = p) (j : Fin k) :
    pKeyN n m t k y i (Fin.natAdd (t + 1) j) =
      if (i : ℕ) % 2 = 0 then y (uv m k p j) else y (vv m k p j) := by
  have e : (⟨(i : ℕ) / 2, by omega⟩ : Fin m) = p := Fin.ext hp
  simp [pKeyN, hi, e]

/-- Output position of bit `j` of the key of rank `2p`. -/
def outA (hm : 2 * m ≤ n) (p : Fin m) (j : Fin k) : Fin (n * (t + 1 + k)) :=
  pos (⟨2 * p, by omega⟩ : Fin n) (Fin.natAdd (t + 1) j)

/-- Output position of bit `j` of the key of rank `2p+1`. -/
def outB (hm : 2 * m ≤ n) (p : Fin m) (j : Fin k) : Fin (n * (t + 1 + k)) :=
  pos (⟨2 * p + 1, by omega⟩ : Fin n) (Fin.natAdd (t + 1) j)

theorem sA_two (y : Fin (m + (m * k + m * k)) → Bool) (p : Fin m) :
    sA y (2 * p) = y (sv m k p) := by
  have h : 2 * (p : ℕ) < 2 * m := by have := p.isLt; omega
  have e : (⟨2 * (p : ℕ) / 2, by omega⟩ : Fin m) = p := Fin.ext (by show 2 * (p : ℕ) / 2 = p; omega)
  simp [sA, h, e]

theorem pEN_outA (hP : MP n m t b')
    {C : Circuit (fullSignature 2 Bool) (n * (t + 1 + k) + n * (b' + 1)) (n * (t + 1 + k))}
    (hC : IsPlace (b' + 1) C) (y : Fin (m + (m * k + m * k)) → Bool) (p : Fin m) (j : Fin k) :
    C.eval B2 (pEN n m t k b' y) (outA hP.hm p j) =
      mA (fun a : Fin m × Fin k => sv m k a.1) (fun a => uv m k a.1 a.2)
        (fun a => vv m k a.1 a.2) (p, j) y := by
  have hm := hP.hm
  have hp2 : 2 * (p : ℕ) < 2 * m := by have := p.isLt; omega
  have h := place_out_of_perm hC (pPermN y hP.hm)
    (fun i => (pEN_rank hP y i).trans (pPermN_val y hP.hm i).symm) (pEN_ord hP y)
    ⟨2 * p, by omega⟩
  have h2 := congrFun h (Fin.natAdd (t + 1) j)
  rw [pEN_keys, key_ofKeys, pPermN_symm] at h2
  change C.eval B2 (pEN n m t k b' y) (pos _ (Fin.natAdd (t + 1) j)) = _ at h2
  unfold outA
  rw [h2]
  have hs := sA_two y p
  change pKeyN n m t k y (gN y ⟨2 * p, by omega⟩ hP.hm) (Fin.natAdd (t + 1) j) = _
  cases hy : y (sv m k p)
  · rw [hy] at hs
    have hg := gN_val_false y hP.hm ⟨2 * p, by omega⟩ hs
    rw [pKeyN_low y (by simp only [hg]; exact hp2) p (by simp only [hg]; omega) j]
    simp [hg, mA, hy]
  · rw [hy] at hs
    have hg := gN_val_true y hP.hm ⟨2 * p, by omega⟩ hs
    simp only [Nat.mul_mod_right, ite_true] at hg
    rw [pKeyN_low y (by simp only [hg]; omega) p (by simp only [hg]; omega) j]
    simp [hg, mA, hy]

theorem pEN_outB (hP : MP n m t b')
    {C : Circuit (fullSignature 2 Bool) (n * (t + 1 + k) + n * (b' + 1)) (n * (t + 1 + k))}
    (hC : IsPlace (b' + 1) C) (y : Fin (m + (m * k + m * k)) → Bool) (p : Fin m) (j : Fin k) :
    C.eval B2 (pEN n m t k b' y) (outB hP.hm p j) =
      mB (fun a : Fin m × Fin k => sv m k a.1) (fun a => uv m k a.1 a.2)
        (fun a => vv m k a.1 a.2) (p, j) y := by
  have hm := hP.hm
  have hp2 : 2 * (p : ℕ) + 1 < 2 * m := by have := p.isLt; omega
  have h := place_out_of_perm hC (pPermN y hP.hm)
    (fun i => (pEN_rank hP y i).trans (pPermN_val y hP.hm i).symm) (pEN_ord hP y)
    ⟨2 * p + 1, by omega⟩
  have h2 := congrFun h (Fin.natAdd (t + 1) j)
  rw [pEN_keys, key_ofKeys, pPermN_symm] at h2
  change C.eval B2 (pEN n m t k b' y) (pos _ (Fin.natAdd (t + 1) j)) = _ at h2
  unfold outB
  rw [h2]
  have hs : sA y (2 * p + 1) = y (sv m k p) := by
    have e : (⟨(2 * (p : ℕ) + 1) / 2, by omega⟩ : Fin m) = p := Fin.ext (by show (2 * (p : ℕ) + 1) / 2 = p; omega)
    simp [sA, hp2, e]
  change pKeyN n m t k y (gN y ⟨2 * p + 1, by omega⟩ hP.hm) (Fin.natAdd (t + 1) j) = _
  cases hy : y (sv m k p)
  · rw [hy] at hs
    have hg := gN_val_false y hP.hm ⟨2 * p + 1, by omega⟩ hs
    rw [pKeyN_low y (by simp only [hg]; exact hp2) p (by simp only [hg]; omega) j]
    simp [hg, mB, hy]
  · rw [hy] at hs
    have hg := gN_val_true y hP.hm ⟨2 * p + 1, by omega⟩ hs
    have hodd : (2 * (p : ℕ) + 1) % 2 ≠ 0 := by omega
    simp only [hodd, ite_false] at hg
    rw [pKeyN_low y (by simp only [hg]; omega) p (by simp only [hg]; omega) j]
    simp [hg, mB, hy]


/-- Output selection: the ranks `2p` and `2p + 1`, bit `j` of the free part. -/
def selN (hm : 2 * m ≤ n) : Fin (m * k + m * k) → Fin (n * (t + 1 + k)) :=
  Fin.addCases (fun q => outA hm (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
    (fun q => outB hm (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)

/-- **PLACE for `n` keys of width `t + 1 + k` needs `3 m k` gates**, `m = ⌊n/2⌋` swapped pairs. -/
theorem placeMulti_lower (hP : MP n m t b')
    (C : Circuit (fullSignature 2 Bool) (n * (t + 1 + k) + n * (b' + 1)) (n * (t + 1 + k)))
    (hC : IsPlace (b' + 1) C) : 3 * (m * k) ≤ C.size := by
  let S : Fin m × Fin k → Fin (m + (m * k + m * k)) := fun a => sv m k a.1
  let U : Fin m × Fin k → Fin (m + (m * k + m * k)) := fun a => uv m k a.1 a.2
  let V : Fin m × Fin k → Fin (m + (m * k + m * k)) := fun a => vv m k a.1 a.2
  have hA : ∀ a : Fin m × Fin k,
      (fun y => C.eval B2 (pEN n m t k b' y) (selN hP.hm (Fin.castAdd (m * k) (finProdFinEquiv a)))) =
        mA S U V a := by
    intro a; funext y
    simp only [selN, Fin.addCases_left, Equiv.symm_apply_apply]
    exact pEN_outA hP hC y a.1 a.2
  have hB : ∀ a : Fin m × Fin k,
      (fun y => C.eval B2 (pEN n m t k b' y) (selN hP.hm (Fin.natAdd (m * k) (finProdFinEquiv a)))) =
        mB S U V a := by
    intro a; funext y
    simp only [selN, Fin.addCases_right, Equiv.symm_apply_apply]
    exact pEN_outB hP hC y a.1 a.2
  have hnt : ∀ q, ¬Triv (fun y => C.eval B2 (pEN n m t k b' y) (selN hP.hm q)) := by
    intro q
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · have := hA (finProdFinEquiv.symm q)
      rw [Equiv.apply_symm_apply] at this
      rw [this]; exact swapA_not_triv ((mswapVars (m := m) (k := k)).single _) 0
    · have := hB (finProdFinEquiv.symm q)
      rw [Equiv.apply_symm_apply] at this
      rw [this]; exact swapB_not_triv ((mswapVars (m := m) (k := k)).single _) 0
  obtain ⟨C', hsz, hev⟩ := place2_restrict_circuit (pEN n m t k b') (fun p => pEN_triv p) C
    (selN hP.hm) hnt
  have hb3 := mswap_family_bound (mswapVars (m := m) (k := k)) Finset.univ (gateSet C'.program B2)
    (sl_gateSet C'.program B2 (fanInAtMost_two_full C'.program))
    (fun a _ => ⟨by
        have h := isWire_wireFunction C'.program B2
          (C'.outputs (Fin.castAdd (m * k) (finProdFinEquiv a)))
        have e : (fun y => C'.eval B2 y (Fin.castAdd (m * k) (finProdFinEquiv a))) = mA S U V a := by
          funext y; rw [hev, ← hA a]
        rw [← e]; exact h, by
        have h := isWire_wireFunction C'.program B2
          (C'.outputs (Fin.natAdd (m * k) (finProdFinEquiv a)))
        have e : (fun y => C'.eval B2 y (Fin.natAdd (m * k) (finProdFinEquiv a))) = mB S U V a := by
          funext y; rw [hev, ← hB a]
        rw [← e]; exact h⟩)
  have hc : (gateSet C'.program B2).card ≤ C'.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C'.size)))
      (f := fun j => C'.program.gateFunction B2 j))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hb3
  have := (N_le_card (gateSet C'.program B2))
  omega

/-- **Width form, any number of keys.**  For `2 ≤ n ≤ 2^b` keys of width `w` and `t = ⌈log₂ ⌊n/2⌋⌉`:
`3 * ⌊n/2⌋ * (w - 1 - t) ≤ size`. -/
theorem placeN_lower_pairs {n b w : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) (hnb : n ≤ 2 ^ b)
    (C : Circuit (fullSignature 2 Bool) (n * w + n * b) (n * w)) (hC : IsPlace b C) :
    3 * (n / 2) * (w - 1 - Nat.clog 2 (n / 2)) ≤ C.size := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  by_cases hw : Nat.clog 2 (n / 2) + 1 ≤ w
  · obtain ⟨k, rfl⟩ : ∃ k, w = Nat.clog 2 (n / 2) + 1 + k := ⟨w - (Nat.clog 2 (n / 2) + 1), by omega⟩
    have hmt : n / 2 ≤ 2 ^ Nat.clog 2 (n / 2) := Nat.le_pow_clog (by norm_num) _
    have := placeMulti_lower (n := n) (m := n / 2) (t := Nat.clog 2 (n / 2)) (k := k) (b' := b')
      ⟨by omega, hmt, hnb⟩ C hC
    have e : Nat.clog 2 (n / 2) + 1 + k - 1 - Nat.clog 2 (n / 2) = k := by omega
    rw [e]
    nlinarith
  · have : w - 1 - Nat.clog 2 (n / 2) = 0 := by omega
    rw [this]; simp

/-- **Three keys, closed form.**  `PLACE(3, w) ≥ 3 (w - 1)` (one swapped pair, `⌊3/2⌋ = 1`). -/
theorem place3_lower_closed {w : ℕ}
    (C : Circuit (fullSignature 2 Bool) (3 * w + 3 * 2) (3 * w)) (hC : IsPlace 2 C) :
    3 * (w - 1) ≤ C.size := by
  have := placeN_lower_pairs (n := 3) (b := 2) (w := w) (by norm_num) (by norm_num)
    (by norm_num) C hC
  have e : Nat.clog 2 (3 / 2) = 0 := by decide
  simpa [e] using this

end multi

end SortVsCheck
