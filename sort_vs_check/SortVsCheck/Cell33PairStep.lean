module

public import SortVsCheck.Cell33ThinAdapt
public import SortVsCheck.Cell33Theta

/-!
# Three keys: an amortised (two-column) width step instead of `WidthStep 3 8`

`WidthStep 3 8` needs `8` classes per added bit; the proved cell only gives `7` in the isolated
mask case (`IsolatedMaskOpen`).  The checker for three keys costs `8 * w - 5`.  Only the AVERAGE
of `8` per bit matters, with one class of slack at the base:

* `WidthStep2 n c`: two more bits cost `c` more classes (`B -> B + c`, `w -> w + 2`).
* `strictSeparation_three_of_pairStep : WidthStep2 3 16 -> StrictSeparation 3 w` for all `w ≥ 2`
  (even `w = 2 + 2k` from the proved base `12`, odd `w = 3 + 2k` from the proved base `20`).
  The margin is exactly `1` at every width, so `16` cannot be weakened to `15`.
* `AmortPeel`: the family-level (per-family, not per-bound) statement: every 3-key sorter family
  at width `w + 3` either peels one bit with `8` fewer classes, or two bits with `16` fewer.
  `strictSeparation_three_of_amortPeel : AmortPeel -> StrictSeparation 3 w` for `w ≥ 2`.
  This is implied by `WidthStep 3 8`-style peels but is strictly weaker: a `7`-peel is allowed
  provided the family also admits a `16`-kill over two bits.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- Two more bits per key cost `c` more classes. -/
def WidthStep2 (n c : ℕ) : Prop :=
  ∀ w B : ℕ, 1 ≤ w → SortFamBound n w B → SortFamBound n (w + 2) (B + c)

theorem widthStep2_of_widthStep {n c : ℕ} (h : WidthStep n c) : WidthStep2 n (c + c) := by
  intro w B hw hB
  have := h (w + 1) (B + c) (by omega) (h w B hw hB)
  rwa [show B + c + c = B + (c + c) by ring] at this

theorem sortFamBound_add2 {n c : ℕ} (h : WidthStep2 n c) {w B : ℕ} (hw : 1 ≤ w)
    (hB : SortFamBound n w B) : ∀ k : ℕ, SortFamBound n (w + 2 * k) (B + k * c)
  | 0 => by simpa using hB
  | k + 1 => by
    have := h (w + 2 * k) (B + k * c) (by omega) (sortFamBound_add2 h hw hB k)
    rw [show w + 2 * (k + 1) = w + 2 * k + 2 by ring,
      show B + (k + 1) * c = B + k * c + c by ring]
    exact this

theorem sortFamBound_mono {n w B B' : ℕ} (h : SortFamBound n w B) (hle : B' ≤ B) :
    SortFamBound n w B' := fun S F hF hS hW => le_trans hle (h S F hF hS hW)

/-- **Reduction.** A two-column step of `16` classes gives strict separation of sorting over
checking for three keys at every width `w ≥ 2`. -/
theorem strictSeparation_three_of_pairStep (H : WidthStep2 3 16) {w : ℕ} (hw : 2 ≤ w) :
    StrictSeparation 3 w := by
  rcases Nat.even_or_odd' w with ⟨k, hk | hk⟩
  · -- even: `w = 2 * k`, base at width 2 (bound 12), `k - 1` double steps
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := sortFamBound_add2 H (w := 2) (B := 2 * 3 * 2 + 3 - 3) (by omega)
      (sortFamBound_general (by omega) 2 (by omega)) j
    rw [show 2 + 2 * j = w by omega] at h
    exact strictSeparation_of_sortFamBound (by omega) (by omega) h (by omega)
  · -- odd: `w = 2 * k + 1`, `k ≥ 2`, base at width 3 (bound 20), `k - 1` double steps
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := sortFamBound_add2 H (w := 3) (B := 20) (by omega) sortFamBound_three_three j
    rw [show 3 + 2 * j = w by omega] at h
    exact strictSeparation_of_sortFamBound (by omega) (by omega) h (by omega)

/-- Three more bits per key cost `c` more classes. -/
def WidthStep3 (n c : ℕ) : Prop :=
  ∀ w B : ℕ, 1 ≤ w → SortFamBound n w B → SortFamBound n (w + 3) (B + c)

theorem sortFamBound_add3 {n c : ℕ} (h : WidthStep3 n c) {w B : ℕ} (hw : 1 ≤ w)
    (hB : SortFamBound n w B) : ∀ k : ℕ, SortFamBound n (w + 3 * k) (B + k * c)
  | 0 => by simpa using hB
  | k + 1 => by
    have := h (w + 3 * k) (B + k * c) (by omega) (sortFamBound_add3 h hw hB k)
    rw [show w + 3 * (k + 1) = w + 3 * k + 3 by ring,
      show B + (k + 1) * c = B + k * c + c by ring]
    exact this

/-- A three-column step of `24` also suffices, for every width `w ≥ 1` (bases `6`, `12`, `20` at
widths `1`, `2`, `3` have margins `3`, `1`, `1`). -/
theorem strictSeparation_three_of_tripleStep (H : WidthStep3 3 24) {w : ℕ} (hw : 1 ≤ w) :
    StrictSeparation 3 w := by
  obtain ⟨k, hk⟩ : ∃ k, w = 3 * k + 1 ∨ w = 3 * k + 2 ∨ w = 3 * k + 3 := ⟨(w - 1) / 3, by omega⟩
  rcases hk with hk | hk | hk
  · have h := sortFamBound_add3 H (w := 1) (B := 2 * 3 * 1 + 3 - 3) (by omega)
      (sortFamBound_general (by omega) 1 (by omega)) k
    rw [show 1 + 3 * k = w by omega] at h
    exact strictSeparation_of_sortFamBound (by omega) (by omega) h (by omega)
  · have h := sortFamBound_add3 H (w := 2) (B := 2 * 3 * 2 + 3 - 3) (by omega)
      (sortFamBound_general (by omega) 2 (by omega)) k
    rw [show 2 + 3 * k = w by omega] at h
    exact strictSeparation_of_sortFamBound (by omega) (by omega) h (by omega)
  · have h := sortFamBound_add3 H (w := 3) (B := 20) (by omega) sortFamBound_three_three k
    rw [show 3 + 3 * k = w by omega] at h
    exact strictSeparation_of_sortFamBound (by omega) (by omega) h (by omega)

theorem widthStep3_of_widthStep {n c : ℕ} (h : WidthStep n c) : WidthStep3 n (c + c + c) := by
  intro w B hw hB
  have := h (w + 2) (B + c + c) (by omega) (h (w + 1) (B + c) (by omega) (h w B hw hB))
  rwa [show B + c + c + c = B + (c + c + c) by ring] at this

/-- Sanity: the existing one-bit step gives both. -/
theorem strictSeparation_three_of_eight_via_pair (H : WidthStep 3 8) {w : ℕ} (hw : 2 ≤ w) :
    StrictSeparation 3 w := strictSeparation_three_of_pairStep (widthStep2_of_widthStep H) hw

/-- **Family-level amortised peel.** Every 3-key sorter family at width `w + 3` either has a
one-bit peel losing `8` classes, or a two-bit peel (to width `w + 1`) losing `16`. -/
def AmortPeel : Prop :=
  ∀ (w : ℕ) (F : (Fin (3 * (w + 3)) → Bool) → Fin (3 * (w + 3)) → Bool)
    (S : Finset (BF (3 * (w + 3)))), IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    Peel 3 (w + 1) 8 S ∨
    ∃ (S' : Finset (BF (3 * (w + 1)))) (G : (Fin (3 * (w + 1)) → Bool) → Fin (3 * (w + 1)) → Bool),
      IsSort G ∧ SL S' ∧ (∀ p, IsWire S' (fun z => G z p)) ∧ N S' + 16 ≤ N S

theorem sortFamBound_of_amortPeel (H : AmortPeel) : ∀ u : ℕ, SortFamBound 3 (u + 1) (8 * (u + 1) - 4)
  | 0 => sortFamBound_mono (sortFamBound_general (n := 3) (by omega) 1 (by omega)) (by omega)
  | 1 => sortFamBound_mono (sortFamBound_general (n := 3) (by omega) 2 (by omega)) (by omega)
  | u + 2 => by
    have h1 := sortFamBound_of_amortPeel H (u + 1)
    have h0 := sortFamBound_of_amortPeel H u
    intro S F hF hS hW
    rcases H u F S hF hS hW with ⟨S', G, hG, hS', hW', hN⟩ | ⟨S', G, hG, hS', hW', hN⟩
    · have := h1 S' G hG hS' hW'
      omega
    · have := h0 S' G hG hS' hW'
      omega

/-- The amortised peel gives strict separation for three keys at every width `≥ 2`. -/
theorem strictSeparation_three_of_amortPeel (H : AmortPeel) {w : ℕ} (hw : 2 ≤ w) :
    StrictSeparation 3 w := by
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
  exact strictSeparation_of_sortFamBound (by omega) (by omega) (sortFamBound_of_amortPeel H u)
    (by omega)

end SortVsCheck
