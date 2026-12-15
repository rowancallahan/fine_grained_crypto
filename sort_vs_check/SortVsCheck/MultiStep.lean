module

public import SortVsCheck.Cell33PairStep
public import SortVsCheck.AstraMuxStep

/-!
# Multi-bit width steps: what a `k`-bit step has to give

Notation: `B(w)` is a family bound for three keys of `w` bits. The three-key checker costs `8w - 5`,
so `StrictSeparation 3 w` needs `B(w) > 8w - 5`. The margin `B(w) - (8w - 5)` is `1` at the proved
base `(w, B) = (3, 20)` and `3` at `(1, 6)`.

* `KStepFrom n k g w0`: a `k`-bit step of gain `g` from every width `w ≥ w0`.
  `KStep n k g` is the case `w0 = 1`. `KStep n 1 c = WidthStep n c`, `KStep n 2 c = WidthStep2 n c`,
  `KStep n 3 c = WidthStep3 n c` (`kStep_one_iff`, `kStep_two_iff`, `kStep_three_iff`).
* Composition: `sortFamBound_addK`, floor form `sortFamBound_floor`, mixed chains
  `sortFamBound_chain` (a list of `(k, g)` steps).
* Exactly what is needed (all proved arithmetic):
  - `strictSeparation_three_of_chain`: `8 (w + Σk) < B + Σg + 5` suffices; the net deficit
    `Σ(8k - g)` must stay below the base margin (`chain_loss_bound`: `c` classes lost per step
    allow fewer than `B + 5 - 8w` steps in total, so a constant loss per step is fatal).
  - `strictSeparation_three_of_kStep`: a `k`-step with `g ≥ 8k` separates every width `≥ w0`,
    given bases at the `k` widths `w0 .. w0+k-1` above the checker.
  - `strictSeparation_three_of_kStep_plus_one`: `g ≥ 8k + 1` separates for all large `w`, any base.
  - `kStep_block`: a step with gain `8k + e` plus `e` of the proved one-bit 7-steps is a clean
    `8`-per-bit step (this is how "occasionally `8k+1`" repays the proved `7`s).
  - `kStep_seven`: the proved one-bit step gives `KStep 3 k (7k)`; a `k`-step must beat this by `k`.
* Open: `TwoStepOpen` (= `WidthStep2 3 16`), and its decomposition through the double-zero
  residual (`TwoLevelLossOpen`, `TwoLevelResidualOpen`, `twoStepOpen_of_loss_residual`).
  Small-case data: `data/core/STATUS_multibit.md`.
-/

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-! ### `k`-bit steps and their composition -/

/-- A `k`-bit step of gain `g`, available from every width `w ≥ w0`. -/
def KStepFrom (n k g w0 : ℕ) : Prop :=
  ∀ w B : ℕ, w0 ≤ w → SortFamBound n w B → SortFamBound n (w + k) (B + g)

/-- A `k`-bit step of gain `g` from every width `w ≥ 1`. -/
abbrev KStep (n k g : ℕ) : Prop := KStepFrom n k g 1

theorem kStep_one_iff {n c : ℕ} : KStep n 1 c ↔ WidthStep n c := Iff.rfl

theorem kStep_two_iff {n c : ℕ} : KStep n 2 c ↔ WidthStep2 n c := Iff.rfl

theorem kStep_three_iff {n c : ℕ} : KStep n 3 c ↔ WidthStep3 n c := Iff.rfl

theorem kStepFrom_mono {n k g w0 w1 : ℕ} (h : KStepFrom n k g w0) (hw : w0 ≤ w1) :
    KStepFrom n k g w1 := fun w B hw' hB => h w B (hw.trans hw') hB

/-- `k` iterations of a `k`-bit step. -/
theorem sortFamBound_addK {n k g w0 : ℕ} (h : KStepFrom n k g w0) {w B : ℕ} (hw : w0 ≤ w)
    (hB : SortFamBound n w B) : ∀ j : ℕ, SortFamBound n (w + k * j) (B + j * g)
  | 0 => by simpa using hB
  | j + 1 => by
    have := h (w + k * j) (B + j * g) (by omega) (sortFamBound_addK h hw hB j)
    rw [show w + k * (j + 1) = w + k * j + k by ring,
      show B + (j + 1) * g = B + j * g + g by ring]
    exact this

/-- Floor form. If `B0` holds at each of the `k` widths `w0, ..., w0 + k - 1`, then
`B0 + g * ⌊(w - w0) / k⌋` holds at every `w ≥ w0`. -/
theorem sortFamBound_floor {n k g w0 B0 : ℕ} (hk : 0 < k) (h : KStepFrom n k g w0)
    (hB : ∀ r, r < k → SortFamBound n (w0 + r) B0) :
    ∀ w, w0 ≤ w → SortFamBound n w (B0 + (w - w0) / k * g) := by
  intro w hw
  have hr : (w - w0) % k < k := Nat.mod_lt _ hk
  have := sortFamBound_addK h (w := w0 + (w - w0) % k) (by omega) (hB _ hr) ((w - w0) / k)
  have e : w0 + (w - w0) % k + k * ((w - w0) / k) = w := by
    have := Nat.mod_add_div (w - w0) k
    omega
  rw [e] at this
  exact this

/-- A list of steps `(k, g)`, each available from width `w0`, composes. -/
theorem sortFamBound_chain {n w0 : ℕ} :
    ∀ (L : List (ℕ × ℕ)), (∀ p ∈ L, KStepFrom n p.1 p.2 w0) →
    ∀ {w B : ℕ}, w0 ≤ w → SortFamBound n w B →
      SortFamBound n (w + (L.map Prod.fst).sum) (B + (L.map Prod.snd).sum)
  | [], _, w, B, _, hB => by simpa using hB
  | p :: L, hL, w, B, hw, hB => by
    have h1 := hL p (by simp) w B hw hB
    have h2 := sortFamBound_chain L (fun q hq => hL q (by simp [hq])) (w := w + p.1)
      (B := B + p.2) (by omega) h1
    simp only [List.map_cons, List.sum_cons]
    rw [show w + (p.1 + (L.map Prod.fst).sum) = w + p.1 + (L.map Prod.fst).sum by ring,
      show B + (p.2 + (L.map Prod.snd).sum) = B + p.2 + (L.map Prod.snd).sum by ring]
    exact h2

/-! ### The proved one-bit step, iterated -/

theorem kStep_of_widthStep {n c : ℕ} (h : WidthStep n c) (k : ℕ) : KStep n k (k * c) :=
  fun w B hw hB => by
    have := sortFamBound_add h hw hB k
    rwa [show B + k * c = B + k * c from rfl] at this

/-- The proved seven-class step, `k` bits at once. -/
theorem kStep_seven (k : ℕ) : KStep 3 k (7 * k) := by
  have := kStep_of_widthStep widthStep_three_seven k
  rwa [Nat.mul_comm k 7] at this

/-- A step of gain `8k + e` followed by `e` proved one-bit steps (gain `7` each) is a clean
`8`-per-bit step of `k + e` bits. -/
theorem kStep_block {k e w0 : ℕ} (hw0 : 1 ≤ w0) (h : KStepFrom 3 k (8 * k + e) w0) :
    KStepFrom 3 (k + e) (8 * (k + e)) w0 := by
  intro w B hw hB
  have h1 := h w B hw hB
  have h2 := sortFamBound_add widthStep_three_seven (w := w + k) (B := B + (8 * k + e))
    (by omega) h1 e
  rw [show w + k + e = w + (k + e) by ring,
    show B + (8 * k + e) + e * 7 = B + 8 * (k + e) by ring] at h2
  exact h2

/-! ### What is needed for separation -/

/-- Three keys: the family bound beats the checker `8 W - 5` iff `8 W < B + 5`. -/
theorem strictSeparation_three_of_bound {W B : ℕ} (hW : 1 ≤ W) (h : SortFamBound 3 W B)
    (hB : 8 * W < B + 5) : StrictSeparation 3 W :=
  strictSeparation_of_sortFamBound (by omega) hW h (by omega)

/-- **Chain form.** From a base bound `B` at width `w ≥ max 1 w0`, steps `(k_i, g_i)` give
separation at width `w + Σk` as soon as `8 (w + Σk) < B + Σg + 5`, i.e. the deficit
`Σ (8 k_i - g_i)` is below the base margin `B + 5 - 8 w`. -/
theorem strictSeparation_three_of_chain {w0 w B : ℕ} (hw : 1 ≤ w) (hw0 : w0 ≤ w)
    (hB : SortFamBound 3 w B) (L : List (ℕ × ℕ)) (hL : ∀ p ∈ L, KStepFrom 3 p.1 p.2 w0)
    (hsep : 8 * (w + (L.map Prod.fst).sum) < B + (L.map Prod.snd).sum + 5) :
    StrictSeparation 3 (w + (L.map Prod.fst).sum) :=
  strictSeparation_three_of_bound (by omega) (sortFamBound_chain L hL hw0 hB) hsep

/-- The same condition in terms of the integer deficit. -/
theorem chain_sep_iff_deficit (w B : ℕ) (L : List (ℕ × ℕ)) :
    8 * (w + (L.map Prod.fst).sum) < B + (L.map Prod.snd).sum + 5 ↔
      (8 * ((L.map Prod.fst).sum : ℤ) - ((L.map Prod.snd).sum : ℤ)) < (B : ℤ) + 5 - 8 * w := by
  constructor <;> intro h <;> omega

/-- **A constant loss per step is fatal.** If every step has `g + c ≤ 8 k`, separation by the
chain needs `8 w + c * (number of steps) < B + 5`. -/
theorem chain_loss_bound {w B c : ℕ} (L : List (ℕ × ℕ)) (hL : ∀ p ∈ L, p.2 + c ≤ 8 * p.1)
    (hsep : 8 * (w + (L.map Prod.fst).sum) < B + (L.map Prod.snd).sum + 5) :
    8 * w + c * L.length < B + 5 := by
  have key : ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.2 + c ≤ 8 * p.1) →
      (L.map Prod.snd).sum + c * L.length ≤ 8 * (L.map Prod.fst).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons p L ih =>
      intro h
      have h1 := h p (by simp)
      have h2 := ih (fun q hq => h q (by simp [hq]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
  have := key L hL
  omega

/-- With losing steps (`g + c ≤ 8k`, `c ≥ 1`) a chain longer than `B + 5` never separates. -/
theorem chain_too_long {w B c : ℕ} (hc : 1 ≤ c) (L : List (ℕ × ℕ))
    (hL : ∀ p ∈ L, p.2 + c ≤ 8 * p.1) (hlen : B + 5 ≤ L.length) :
    ¬ 8 * (w + (L.map Prod.fst).sum) < B + (L.map Prod.snd).sum + 5 := by
  intro h
  have := chain_loss_bound L hL h
  nlinarith

/-- **`g ≥ 8k` suffices.** If a `k`-step of gain `≥ 8k` is available from `w0 ≥ 1` and the `k`
base widths `w0, ..., w0 + k - 1` carry bounds `Bs r` above the checker, every width `≥ w0`
separates. -/
theorem strictSeparation_three_of_kStep {k g w0 : ℕ} {Bs : ℕ → ℕ} (hk : 0 < k) (hw0 : 1 ≤ w0)
    (h : KStepFrom 3 k g w0) (hg : 8 * k ≤ g)
    (hB : ∀ r, r < k → SortFamBound 3 (w0 + r) (Bs r))
    (hm : ∀ r, r < k → 8 * (w0 + r) < Bs r + 5) :
    ∀ w, w0 ≤ w → StrictSeparation 3 w := by
  intro w hw
  have hr : (w - w0) % k < k := Nat.mod_lt _ hk
  have h1 := sortFamBound_addK h (w := w0 + (w - w0) % k) (by omega) (hB _ hr) ((w - w0) / k)
  have e : w0 + (w - w0) % k + k * ((w - w0) / k) = w := by
    have := Nat.mod_add_div (w - w0) k
    omega
  rw [e] at h1
  refine strictSeparation_three_of_bound (by omega) h1 ?_
  have h2 : (w - w0) / k * (8 * k) ≤ (w - w0) / k * g := Nat.mul_le_mul_left _ hg
  have h3 : (w - w0) / k * (8 * k) = 8 * (k * ((w - w0) / k)) := by ring
  have := hm _ hr
  omega

/-- **`g ≥ 8k + 1` suffices for large widths, from any base.** -/
theorem strictSeparation_three_of_kStep_plus_one {k g w0 : ℕ} {Bs : ℕ → ℕ} (hk : 0 < k)
    (hw0 : 1 ≤ w0) (h : KStepFrom 3 k g w0) (hg : 8 * k + 1 ≤ g)
    (hB : ∀ r, r < k → SortFamBound 3 (w0 + r) (Bs r)) :
    ∀ w, w0 + k * (8 * (w0 + k)) ≤ w → StrictSeparation 3 w := by
  intro w hw
  have hq : 8 * (w0 + k) ≤ (w - w0) / k := by
    rw [Nat.le_div_iff_mul_le hk]
    have e : 8 * (w0 + k) * k = k * (8 * (w0 + k)) := by ring
    omega
  have hr : (w - w0) % k < k := Nat.mod_lt _ hk
  have h1 := sortFamBound_addK h (w := w0 + (w - w0) % k) (by omega) (hB _ hr) ((w - w0) / k)
  have e : w0 + (w - w0) % k + k * ((w - w0) / k) = w := by
    have := Nat.mod_add_div (w - w0) k
    omega
  rw [e] at h1
  refine strictSeparation_three_of_bound (by omega) h1 ?_
  have h2 : (w - w0) / k * (8 * k + 1) ≤ (w - w0) / k * g := Nat.mul_le_mul_left _ hg
  have h3 : (w - w0) / k * (8 * k + 1) = 8 * (k * ((w - w0) / k)) + (w - w0) / k := by ring
  omega

/-- With the proved seven-class one-bit step only, `k`-bit steps are `7k`: deficit `k`. -/
theorem kStep_seven_loses_k (k : ℕ) : KStep 3 k (8 * k - k) := by
  have := kStep_seven k
  rwa [show 8 * k - k = 7 * k by omega]

/-! ### The two-bit step: the exact missing lemma -/

/-- **OPEN.** A two-bit step of gain `16` for three keys, from width `1`.
Equals `WidthStep2 3 16`, which gives `StrictSeparation 3 w` for all `w ≥ 2`
(`strictSeparation_three_of_pairStep`). The proved two-bit step is `14 = 7 + 7`. -/
def TwoStepOpen : Prop := KStep 3 2 16

theorem twoStepOpen_iff : TwoStepOpen ↔ WidthStep2 3 16 := Iff.rfl

/-- The proved two-bit step is `14`. -/
theorem kStep_two_fourteen : KStep 3 2 14 := kStep_seven 2

/-- CONDITIONAL: `TwoStepOpen` separates every width `≥ 2` (two-column step of gain `16`). -/
theorem strictSeparation_three_of_twoStepOpen (H : TwoStepOpen) {w : ℕ} (hw : 2 ≤ w) :
    StrictSeparation 3 w :=
  strictSeparation_three_of_pairStep H hw

/-- CONDITIONAL, from the generic lemma: bases `20` at width `3` and `12` at width `2` give the
same. (The generic hypothesis `8 * (w0 + r) < Bs r + 5` reads `16 < 17` and `24 < 25`.) -/
theorem strictSeparation_three_of_twoStepOpen' (H : TwoStepOpen) :
    ∀ w, 2 ≤ w → StrictSeparation 3 w := by
  have hB : ∀ r, r < 2 → SortFamBound 3 (2 + r) (12 + 8 * r) := by
    intro r hr
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · exact sortFamBound_general (by omega) 2 (by omega)
    · exact sortFamBound_three_three
  exact strictSeparation_three_of_kStep (k := 2) (g := 16) (w0 := 2) (Bs := fun r => 12 + 8 * r)
    (by omega) (by omega) (kStepFrom_mono H (by omega)) (by omega) hB (by intro r hr; omega)

/-- Zero (`c = false`) or one (`c = true`) the top two bits of keys `i` and `j` (four fixings),
leaving the third key and all lower bits. The representation keeps the original input type. -/
noncomputable def twoLevelZero {w : ℕ} (S : Finset (BF (3 * (w + 2)))) (i j : Fin 3) (c : Bool) :
    Finset (BF (3 * (w + 2))) :=
  (((S.image (precomp (upd (pos i (0 : Fin (w + 2))) c))).image
      (precomp (upd (pos j (0 : Fin (w + 2))) c))).image
      (precomp (upd (pos i (1 : Fin (w + 2))) c))).image
      (precomp (upd (pos j (1 : Fin (w + 2))) c))

/-- **OPEN (loss half).** Four fixings (two top bits of two keys) lose at least `13` classes.
Four fixings with the proved `3` each give only `12`. -/
def TwoLevelLossOpen : Prop :=
  ∀ (w : ℕ), 1 ≤ w →
    ∀ (S : Finset (BF (3 * (w + 2)))) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∃ (i j : Fin 3) (c : Bool), i ≠ j ∧ N (twoLevelZero S i j c) + 13 ≤ N S

/-- **OPEN (residual half).** The double-two-bit residual has at least `B + 3` classes. At
`w = 1` this is SAT-verified exact: the minimum is `9 = 6 + 3`
(`data/chain27/resid_sat.py 3 0.0=0,0.1=0,2.0=0,2.1=0 G`: `G <= 8` UNSAT, `G = 9` SAT). Note `3`,
not `2 + 2`: the two one-bit levels do not add. -/
def TwoLevelResidualOpen : Prop :=
  ∀ (w B : ℕ), 1 ≤ w → SortFamBound 3 w B →
    ∀ (S : Finset (BF (3 * (w + 2)))) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∀ (i j : Fin 3) (c : Bool), i ≠ j → B + 3 ≤ N (twoLevelZero S i j c)

/-- CONDITIONAL: the two halves give `TwoStepOpen` (`13 + 3 = 16`). -/
theorem twoStepOpen_of_loss_residual (hL : TwoLevelLossOpen) (hR : TwoLevelResidualOpen) :
    TwoStepOpen := by
  intro w B hw hB S F hF hS hW
  obtain ⟨i, j, c, hij, hl⟩ := hL w hw S F hF hS hW
  have := hR w B hw hB S F hF hS hW i j c hij
  omega

end SortVsCheck
